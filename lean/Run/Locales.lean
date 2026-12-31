import Intl.Behaviour
import Protocol.Batch
import Run.Profiles

/-!
# The program for the locale data

`lean-web-locales` looks at the answers that an implementation of ECMA-402 gives from the locale data, and says which of the text's laws they break (`Intl.Implementation.is_lawful`, spec 017 FR4). It answers a line of
JSON for each line of JSON. A request has the `"file"` with the data (`cldr data`), which is read once, and `"ask"` says what is asked:

* `all`, with the `"services"` that whoever asks goes through, and the `"documents"` and `"tags"` that they ask about: `{"wrong": […]}`, the laws that do not hold of what is there for all locales, and of the lists of
  locales, `<service>: <law>`. Another list of services than that of the text is an error, and so are documents and tags that leave a locale out, so that all are asked about (`each_is_asked_about`);
* `locale`, with a `"service"` such as `NumberFormat` and a `"document"` of the data such as `de_AT`: `{"wrong": […]}`, those that do not hold of the data of a locale that has this document, `<locale>: <law>`. A locale
  can be there by two tags, with its script and without it;
* `tag`, with a `"service"` and a `"tag"` such as `ku-IQ`: the same for this locale. Some have no document, since §9.1 asks for less narrow tags with those that have one.

The profile is that of test262, with the time zones that it has.
-/

namespace Run.Locales

open Protocol (Json)

def texts (all : List String) : Json := .arr (all.map .str)

/-- The locales that have a document. -/
def localesWith (I : Intl.Implementation) (document : String) : List String := (I.locales.filter fun (_, name) => name == document).map (·.1)

/-- The locales that nobody asks about who asks for these documents and these tags. -/
def leftOut (I : Intl.Implementation) (documents tags : List String) : List String := (I.locales.filter fun (tag, name) => !documents.contains name && !tags.contains tag).map (·.1)

/-- spec 017 FR4: where none is left out, each locale has a document that is asked about, or its tag is. -/
theorem each_is_asked_about {I : Intl.Implementation} {documents tags : List String} (h : leftOut I documents tags = []) {tag : String} (ht : tag ∈ I.locales.map (·.1)) :
    (∃ document ∈ documents, tag ∈ localesWith I document) ∨ tag ∈ tags := by
  obtain ⟨⟨tag, name⟩, hm, rfl⟩ := List.mem_map.1 ht
  have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h) _ hm
  by_cases hd : name ∈ documents
  · exact .inl ⟨name, hd, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm, by simp⟩, rfl⟩⟩
  · exact .inr (by simpa [hd] using this)

/-- What is wrong with the data of some locales for a service. -/
def wrongInEach (I : Intl.Implementation) (service : String) (locales : List String) : Except String Json :=
  let A := I.behaviour
  if !Intl.services.contains service then .error s!"{service} is none of the services {Intl.services}"
  else if !locales.all (A.available service).contains then .error s!"{service} does not have all of {locales}"
  else .ok (.obj [("wrong", texts (locales.flatMap fun locale => (A.wrongIn Intl.isDecimal service locale).map (locale ++ ": " ++ ·)))])

/-- The texts of a request under a name. -/
def textsAt (name : String) (request : Json) : Except String (List String) := do
  (← request.get name Json.arr?).mapM fun s => s.str?.elim (.error s!"something in {name} is no text") .ok

/-- The answer to a request about an implementation. -/
def answer (I : Intl.Implementation) (request : Json) : Except String Json := do
  let A := I.behaviour
  match ← request.get "ask" Json.str? with
  | "all" =>
    let services ← textsAt "services" request
    let left := leftOut I (← textsAt "documents" request) (← textsAt "tags" request)
    if services != Intl.services then .error s!"the services are {Intl.services}"
    else if !left.isEmpty then .error s!"nobody asks about {left}"
    else return .obj [("wrong", texts (A.wrongInAll ++ services.flatMap fun s => (A.wrongOfService s).map (s ++ ": " ++ ·)))]
  | "locale" =>
    let document ← request.get "document" Json.str?
    let locales := localesWith I document
    if locales.isEmpty then .error s!"no locale has the document {document}"
    else wrongInEach I (← request.get "service" Json.str?) locales
  | "tag" => wrongInEach I (← request.get "service" Json.str?) [← request.get "tag" Json.str?]
  | other => return Protocol.unsupported other

/-- The implementation of the file that was asked about last. -/
abbrev State := Option (String × Intl.Implementation)

/-- The answer to a request, with the data of its file. -/
def respond (state : State) (request : Json) : Except String (IO (Json × State)) := do
  let file ← request.get "file" Json.str?
  return do
    let I ← match state with
      | some (known, I) => if known == file then pure I else load file
      | none => load file
    match answer I request with
    | .ok answer => return (answer, some (file, I))
    | .error why => throw (.userError why)
where
  load (file : String) : IO Intl.Implementation := do
    IO.ofExcept (Run.implementation .test262 (← IO.ofExcept (← Run.readLocales file)))

end Run.Locales

def main : IO UInt32 := Protocol.serveFrom none Run.Locales.respond
