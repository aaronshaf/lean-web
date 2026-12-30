import Pdf.Write

/-!
# What is written is read again

Objects of every kind, made by chance and the same every time, in each kind of file that `Pdf.Write` writes.
-/

namespace Pdf.WriteTest

/-- The next number that looks like chance. -/
def next (seed : Nat) : Nat := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- One of so many. -/
def pick (count seed : Nat) : Nat := seed / 2 ^ 33 % count

def someBytes (count seed : Nat) : ByteArray := (List.range count).foldl (init := (ByteArray.empty, seed)) (fun (bytes, seed) _ =>
  (bytes.push (pick 256 seed).toUInt8, next seed)) |>.1

/-- A name of characters from 1 to 255. -/
def someName (seed : Nat) : String :=
  .ofList (((someBytes (pick 6 seed) (next seed)).toList.filter (· ≠ 0)).map fun c => Char.ofNat c.toNat)

/-- An object that has others in it as deep as `depth` allows. -/
def some' : (depth seed : Nat) → Object
  | 0, seed =>
    let more := next seed
    match pick 7 seed with
    | 0 => .null
    | 1 => .boolean (pick 2 more = 0)
    | 2 => .integer ((pick 200001 more : Int) - 100000)
    | 3 => .real (mkRat ((pick 200001 more : Int) - 100000) (10 ^ pick 6 (next more)))
    | 4 => .string (someBytes (pick 9 more) (next more))
    | 5 => .name (someName more)
    | _ => .reference (pick 999 more + 1) (pick 3 (next more))
  | depth + 1, seed =>
    let more := next seed
    let count := pick 5 more
    let items := (List.range count).map fun i => some' depth (next (more + 977 * (i + 1)))
    match pick 3 seed with
    | 0 => .array items
    | 1 =>
      -- No key is there twice, and a value that is null would not be there.
      let keys := (List.range count).map fun i => s!"{i}{someName (more + i)}"
      .dictionary ((keys.zip items).filter fun (_, item) => !(item matches .null))
    | _ => some' depth more

/-- spec 070 FR1: an object that is written is that object when it is read. -/
def objects_are_read_again : Bool :=
  (List.range 2000).all fun i =>
    let object := some' (i % 5) (next i)
    match Write.object? object with
    | some bytes => match objectsAt ⟨bytes.toArray⟩ 0 with
      | .ok (([read], .dataEnd), _) => read.same object
      | _ => false
    | none => false
#guard objects_are_read_again

/-- spec 070 FR1: every byte in a string and in a name, before a digit and before nothing (7.3.4.2, 7.3.5). -/
def all_bytes_are_read_again : Bool :=
  (List.range 256).all fun c =>
    let read (object : Object) := match (Write.object? object).map fun bytes => objectsAt ⟨bytes.toArray⟩ 0 with
      | some (.ok (([read], .dataEnd), _)) => some read
      | _ => none
    let strings := [⟨#[c.toUInt8, '7'.toUInt8]⟩, ⟨#['x'.toUInt8, c.toUInt8]⟩].map Object.string
    let names := [[Char.ofNat c, '7'], ['x', Char.ofNat c]].map fun name => Object.name (.ofList name)
    strings.all (fun object => read object = some object) && names.all fun name => read name = if c = 0 then none else some name
#guard all_bytes_are_read_again

/-- What a file has, without its lengths and what is only there to hold it. -/
def isRead (bytes : Option ByteArray) (objects : List ((Nat × Nat) × Object)) (trailer : Dictionary) (sections : Nat := 1) : Bool :=
  match bytes.map (File.read ·) with
  | some (.ok file) =>
    let own := file.objects.toList.filterMap fun (number, object) =>
      match object with
      | .stream entries data =>
        if [some (.name "ObjStm"), some (.name "XRef")].contains (entries.lookup "Type") then none
        else some (number, Object.stream (entries.filter (·.1 != "Length")) data)
      | object => some (number, object)
    file.faults.isEmpty && file.sections.length = sections && own = objects
      && trailer.all fun (key, value) => file.trailer.lookup key = some value
  | _ => false

/-- Objects for a file: a catalog, and others whose numbers have gaps, of which some are streams, and none is a reference alone or null. -/
def many (count seed : Nat) : List (Nat × Object) :=
  (1, .dictionary [("Type", .name "Catalog")]) :: ((List.range count).drop 1).filterMap fun i =>
    let own := next (seed + 31 * i)
    let object := if i % 4 = 0 then .stream [("Own", .array [some' 1 own])] (someBytes (pick 40 own) own) else some' 3 own
    if i % 7 = 3 || object matches .null | .reference .. then none else some (i + 1, object)

def trailer : Dictionary := [("Root", .reference 1 0)]

/-- spec 070 FR1: a new file with a table (7.5.1 to 7.5.5), and one with its objects and its section in streams (7.5.7, 7.5.8), are read as
they were written. -/
def new_files_are_read_again : Bool :=
  (List.range 12).all fun i =>
    let objects := many (i * 9) i
    let expected := objects.map fun (number, object) => ((number, 0), object)
    isRead (Write.file? ⟨1, 7⟩ objects trailer) expected trailer
      && isRead (Write.compressedFile? ⟨2, 0⟩ objects trailer (outside := [2]) (each := i + 1)) expected trailer
#guard new_files_are_read_again

/-- spec 070 FR1: an update behind an update (7.5.6): objects that change, that are new, that go, and one that comes again under its number,
with a generation more. The file before it is still there, byte for byte. The first file can have a section of either kind. -/
def updates_are_read_again : Bool :=
  let before := many 30 5
  let one (seed : Nat) : Object := .array [some' 2 seed]
  let step (bytes : ByteArray) (changed : List (Nat × Object)) (gone : List Nat) : Option ByteArray := do
    Write.update? bytes (← (File.read bytes).toOption) changed gone
  let of (changed : List ((Nat × Nat) × Object)) (gone : List Nat) (objects : List ((Nat × Nat) × Object)) :=
    let kept := objects.filter fun ((number, _), _) => !gone.contains number && !changed.any (·.1.1 = number)
    (kept ++ changed).mergeSort fun a b => a.1.1 ≤ b.1.1
  let expected := before.map fun (number, object) => ((number, 0), object)
  let after := of [((2, 0), one 7), ((60, 0), one 8)] [5, 6] expected
  [Write.file? ⟨1, 7⟩ before trailer, Write.compressedFile? ⟨1, 7⟩ before trailer].all fun first =>
    match first with
    | some first =>
      let second := step first [(2, one 7), (60, one 8)] [5, 6]
      let third := second.bind fun second => step second [(5, one 9), (61, one 10)] [60]
      isRead second after trailer 2
        && isRead third (of [((5, 1), one 9), ((61, 0), one 10)] [60] after) (("Size", .integer 62) :: trailer) 3
        && second.any (fun second => second.extract 0 first.size == first)
        -- Of the numbers that were free in the first file one is taken with the generation that its entry says.
        && isRead (step first [(3, one 11)] []) (of [((3, 0), one 11)] [] expected) trailer 2
    | none => false
#guard updates_are_read_again

end Pdf.WriteTest
