import Protocol.Json
import Run.Sha256

/-!
# Inputs

The directory that the front end writes about a program (spec 040 FR9), read and checked: every file is what the
manifest says, and what this reader does not know is refused, never skipped (spec 002 FR13).
-/

namespace Run

open Protocol

/-- What the semantics needs to know about a program. In M1 a program is a page with classic scripts. -/
structure Input where
  /-- the hash of the manifest, which names the input -/
  name     : String
  /-- the version set (spec 003 FR12) -/
  versions : String
  /-- the scripts in the order the page runs them: how the project names each, and its text -/
  scripts  : List (String × String)
  /-- the scenario (spec 041 FR6) -/
  harness  : Json

namespace Input

/-- A value that has to be there. -/
def expect {α : Type} (what : String) : Option α → Except String α
  | some a => .ok a
  | none => .error s!"expected {what}"

/-- The fields of an object, none of which is unknown or there twice. -/
def fields (what : String) (known : List String) : Json → Except String (String → Option Json)
  | j@(.obj given) => do
    let names := given.map (·.1)
    if let some name := names.find? (!known.contains ·) then .error s!"{what} has a field `{name}` that is not known"
    if let some name := names.find? (names.count · > 1) then .error s!"{what} has the field `{name}` twice"
    return (j.field? ·)
  | _ => .error s!"{what} is not an object"

/-- Whether a path of the manifest stays inside the directory. -/
def isInside (path : String) : Bool :=
  !path.isEmpty && (path.splitOn "/").all fun part => !["", ".", ".."].contains part

/-- One entry of `graph.json`: the file and the name of a script. -/
def script (module : Json) : Except String (String × String) := do
  let field ← fields "a module" ["file", "specifier", "kind", "dependencies"] module
  let file ← expect "the file of a module" ((field "file").bind (·.str?))
  let specifier ← expect "the specifier of a module" ((field "specifier").bind (·.str?))
  unless (field "kind").bind (·.str?) == some "script" do
    .error s!"{specifier} is not a classic script; modules are not loaded yet (spec 040 FR4)"
  unless ((field "dependencies").bind (·.arr?)).any (·.isEmpty) do
    .error s!"{specifier} has dependencies; modules are not loaded yet (spec 040 FR4)"
  return (file, specifier)

/-- The input that the files of a directory make; `files` are those that the manifest lists. -/
def ofFiles (name versions : String) (files : List (String × ByteArray)) : Except String Input := do
  let text (file : String) : Except String String := do
    let bytes ← expect s!"{file} in the manifest" ((files.find? (·.1 == file)).map (·.2))
    expect s!"UTF-8 in {file}" (String.fromUTF8? bytes)
  let json (file : String) : Except String Json := do
    (Json.read (← text file)).mapError fun why => s!"{file}: {why}"
  unless versions == "latest" do .error s!"this program has the version set `latest`, not `{versions}`"
  unless (← json "types.json") == .obj [] do .error "the type table is not read yet (spec 040 FR5)"
  let graph ← fields "graph.json" ["modules"] (← json "graph.json")
  let modules ← expect "the modules of graph.json" ((graph "modules").bind (·.arr?))
  let scripts ← modules.mapM script
  let used := ["graph.json", "types.json", "harness.json"] ++ scripts.map (·.1)
  if let some (file, _) := files.find? (!used.contains ·.1) then .error s!"nothing says what {file} is"
  let harness ← json "harness.json"
  let scripts ← scripts.mapM fun (file, specifier) => return (specifier, ← text file)
  return { name, versions, harness, scripts }

/-- Read an input directory. -/
def load (directory : System.FilePath) : ExceptT String IO Input := do
  let read (file : String) : ExceptT String IO ByteArray := do
    -- a `try` here would catch the errors of `ExceptT`, and not those of the file system
    match ← (IO.FS.readBinFile (directory / file)).toBaseIO with
      | .ok bytes => return bytes
      | .error why => throw s!"{file}: {why}"
  let manifest ← read "manifest.json"
  let checked : Except String (String × List (String × String)) := do
    let text ← expect "UTF-8 in manifest.json" (String.fromUTF8? manifest)
    let field ← fields "manifest.json" ["format", "version", "versions", "files"] (← Json.read text)
    unless (field "format").bind (·.str?) == some "lean-web input" do .error "not an input directory"
    unless (field "version").bind (·.nat?) == some 1 do .error "another version of the input format"
    let versions ← expect "a version set" ((field "versions").bind (·.str?))
    let files ← match field "files" with
      | some (.obj files) => files.mapM fun (file, hash) => return (file, ← expect "a hash" hash.str?)
      | _ => .error "expected the files of manifest.json"
    if let some (file, _) := files.find? (!isInside ·.1) then .error s!"`{file}` is outside the input directory"
    return (versions, files)
  let (versions, listed) ← checked
  let files ← listed.mapM fun (file, hash) => do
    let bytes ← read file
    unless Sha256.hash bytes == hash do throw s!"{file} is not the file that the manifest lists"
    return (file, bytes)
  ofFiles (Sha256.hash manifest) versions files

/-! ## Tests -/

/-- Whether `ofFiles` refuses these files with a message that has these words. -/
private def refuses (files : List (String × String)) (words : String) : Bool :=
  let defaults := [("types.json", "{}"), ("harness.json", "{}"),
    ("graph.json", "{\"modules\":[{\"file\":\"modules/0.js\",\"specifier\":\"a.js\",\"kind\":\"script\",\"dependencies\":[]}]}"),
    ("modules/0.js", "1")]
  let rest := defaults.filter fun (file, _) => !files.any (·.1 == file)
  match ofFiles "sha256:0" "latest" ((files ++ rest).map fun (file, text) => (file, text.toUTF8)) with
  | .ok i => words.isEmpty && i.scripts == [("a.js", "1")]
  | .error why => !words.isEmpty && (why.splitOn words).length > 1

/-- spec 040 FR9, spec 002 FR13: the parts of an input are read, and what this reader does not know is refused with its
name. -/
def input_refuses_what_it_does_not_know : Bool :=
  refuses [] "" &&
  refuses [("types.json", "{\"a\":1}")] "type table" &&
  refuses [("graph.json", "{\"modules\":[],\"entry\":0}")] "`entry`" &&
  refuses [("graph.json", "{\"modules\":[]}")] "modules/0.js" &&
  refuses [("graph.json", "{\"modules\":[{\"file\":\"modules/0.js\",\"specifier\":\"a.mjs\",\"kind\":\"module\",\"dependencies\":[]}]}")]
    "a.mjs is not a classic script" &&
  !isInside "../a.js" && !isInside "/a.js" && !isInside "" && isInside "modules/0.js"

#guard input_refuses_what_it_does_not_know

/-- spec 040 FR9: a file that is not there is refused like any other that is not as the manifest says, with its name. -/
def missing_files_are_refused : IO Unit := do
  match ← (load "there is no such directory").run with
  | .error why => unless why.startsWith "manifest.json: " do throw (.userError why)
  | .ok _ => throw (.userError "a directory that does not exist was read")

#eval missing_files_are_refused

end Input
end Run
