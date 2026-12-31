import Pdf.Interactive.Session
import Pdf.SessionTest

/-!
# JavaScript and XFA guard tests (ISO 32000-2, 12.6.4.14, 12.6.4.17, tables 151 and 165, and Annex K)
-/

namespace Pdf.JsXfaGuardTest

private def jsAction : Object := .dictionary [("S", .name "JavaScript"), ("JS", .string "1".toUTF8)]

private def renditionJsAction : Object :=
  .dictionary [("S", .name "Rendition"), ("OP", .integer 0), ("JS", .string "1".toUTF8)]

private def renditionNoJsAction : Object :=
  .dictionary [("S", .name "Rendition"), ("OP", .integer 0)]

private def uriAction : Object := .dictionary [("S", .name "URI"), ("URI", .string "https://a.example/".toUTF8)]

private def pageDict (extra : Dictionary := []) : Object :=
  .dictionary ([("Type", .name "Page"), ("Parent", .reference 2 0),
    ("MediaBox", .array [.integer 0, .integer 0, .integer 100, .integer 100])] ++ extra)

private def fileOf (catalog page : Dictionary) (others : List Object := [])
    (pagesKids : List Object := [.reference 3 0]) : Option File :=
  let objects := [
    (1, .dictionary ([("Type", .name "Catalog"), ("Pages", .reference 2 0)] ++ catalog)),
    (2, .dictionary [("Type", .name "Pages"), ("Kids", .array pagesKids), ("Count", .integer pagesKids.length)]),
    (3, pageDict page)] ++ others.mapIdx fun i object => (10 + i, object)
  match (Write.file? ⟨1, 7⟩ objects [("Root", .reference 1 0)]).map File.read with
  | some (.ok file) => some file
  | _ => none

private def checkOf (catalog page : Dictionary) (others : List Object := [])
    (pagesKids : List Object := [.reference 3 0]) (limits : Limits := {}) : Option (Except Stop (Option String)) :=
  (fileOf catalog page others pagesKids).map (·.unsupported? limits)

private def isNone (catalog page : Dictionary) (others : List Object := []) : Bool :=
  match checkOf catalog page others with
  | some (.ok none) => true
  | _ => false

private def isSome (what : String) (catalog page : Dictionary) (others : List Object := []) : Bool :=
  match checkOf catalog page others with
  | some (.ok (some found)) => found == what
  | _ => false

private def isLimit (what : String) (catalog page : Dictionary) (others : List Object := [])
    (pagesKids : List Object := [.reference 3 0]) (limits : Limits := { depth := 1 }) : Bool :=
  match checkOf catalog page others pagesKids limits with
  | some (.error (.limit found)) => found == what
  | _ => false

private def deepNextChain : Nat → Object
  | 0 => jsAction
  | n + 1 => .dictionary [("S", .name "URI"), ("URI", .string "https://a.example/".toUTF8), ("Next", deepNextChain n)]

/-- spec 070 FR16: a document with JavaScript in catalog `OpenAction` (including chained `Next`), catalog `AA`, the `JavaScript` name tree,
an outline item's `A` (table 151), a rendition action's `JS` (12.6.4.14), a page's `AA`, `NA` or `PA` of its navigation nodes (table 165), an
annotation's `A` or `AA`, or a field's or nested
kid field's `A` or `AA`, or with an `AcroForm` `XFA` entry, is reported as unsupported by name; clean documents and cyclic non-JavaScript
structures return `none`. -/
def documents_with_javascript_or_xfa_stop_when_checked : Bool :=
  let js := "JavaScript (12.6.4.17)"
  let xfa := "XFA (Annex K)"
  let clean := isNone [] []
  let destOpen := isNone [("OpenAction", .array [.reference 3 0, .name "Fit"])] []
  let uriOpen := isNone [("OpenAction", uriAction)] []
  let renditionClean := isNone [("OpenAction", renditionNoJsAction)] []
  let emptyNames := isNone [("Names", .dictionary [("JavaScript", .dictionary [("Names", .array [])])])] []
  let emptyKids := isNone [("Names", .dictionary [("JavaScript", .dictionary [("Kids", .array [])])])] []
  let nullXfa := isNone [("AcroForm", .dictionary [("Fields", .array []), ("XFA", .null)])] []
  let cyclicNonJs := isNone
    [("OpenAction", .reference 10 0), ("AcroForm", .dictionary [("Fields", .array [.reference 11 0])]),
     ("Outlines", .reference 12 0)]
    []
    [.dictionary [("S", .name "URI"), ("URI", .string "https://a.example/".toUTF8), ("Next", .reference 10 0)],
     .dictionary [("T", .string "f".toUTF8), ("Kids", .array [.reference 11 0])],
     .dictionary [("Type", .name "Outlines"), ("First", .reference 13 0)],
     .dictionary [("Title", .string "top".toUTF8), ("Next", .reference 13 0)]]
  let openDirect := isSome js [("OpenAction", jsAction)] []
  let openRenditionJs := isSome js [("OpenAction", renditionJsAction)] []
  let openChained := isSome js
    [("OpenAction", .reference 10 0)] []
    [.dictionary [("S", .name "GoTo"), ("D", .array [.reference 3 0, .name "Fit"]), ("Next", .array [uriAction, .reference 11 0])],
     jsAction]
  let catalogAA := isSome js [("AA", .dictionary [("WC", jsAction)])] []
  let nameTreeNames := isSome js
    [("Names", .dictionary [("JavaScript", .dictionary [("Names", .array [.string "init".toUTF8, jsAction])])])] []
  let nameTreeKids := isSome js
    [("Names", .dictionary [("JavaScript", .dictionary [("Kids", .array [.reference 10 0])])])] []
    [.dictionary [("Names", .array [.string "init".toUTF8, jsAction])]]
  let outlineItemA := isSome js
    [("Outlines", .reference 10 0)] []
    [.dictionary [("Type", .name "Outlines"), ("First", .reference 11 0)],
     .dictionary [("Title", .string "one".toUTF8), ("Next", .reference 12 0)],
     .dictionary [("Title", .string "two".toUTF8), ("A", jsAction)]]
  let outlineChildRenditionJs := isSome js
    [("Outlines", .reference 10 0)] []
    [.dictionary [("Type", .name "Outlines"), ("First", .reference 11 0)],
     .dictionary [("Title", .string "one".toUTF8), ("First", .reference 12 0)],
     .dictionary [("Title", .string "child".toUTF8), ("A", renditionJsAction)]]
  let pageAA := isSome js [] [("AA", .dictionary [("O", jsAction)])]
  let nodeForward := isSome js [] [("PresSteps", .reference 10 0)]
    [.dictionary [("Type", .name "NavNode"), ("NA", uriAction), ("Next", .reference 11 0)],
     .dictionary [("Type", .name "NavNode"), ("NA", jsAction), ("Prev", .reference 10 0)]]
  let nodeBack := isSome js [] [("PresSteps", .dictionary [("Type", .name "NavNode"), ("PA", jsAction)])]
  let nodesClean := isNone [] [("PresSteps", .reference 10 0)]
    [.dictionary [("Type", .name "NavNode"), ("NA", uriAction), ("Next", .reference 11 0)],
     .dictionary [("Type", .name "NavNode"), ("PA", uriAction), ("Prev", .reference 10 0)]]
  let annotA := isSome js [] [("Annots", .array [.reference 10 0])]
    [.dictionary [("Type", .name "Annot"), ("Subtype", .name "Link"), ("A", jsAction)]]
  let annotAA := isSome js [] [("Annots", .array [.reference 10 0])]
    [.dictionary [("Type", .name "Annot"), ("Subtype", .name "Widget"), ("AA", .dictionary [("E", jsAction)])]]
  let fieldA := isSome js
    [("AcroForm", .dictionary [("Fields", .array [.reference 10 0])])] []
    [.dictionary [("T", .string "btn".toUTF8), ("A", jsAction)]]
  let kidFieldAA := isSome js
    [("AcroForm", .dictionary [("Fields", .array [.reference 10 0])])] []
    [.dictionary [("T", .string "group".toUTF8), ("Kids", .array [.reference 11 0])],
     .dictionary [("T", .string "child".toUTF8), ("AA", .dictionary [("K", jsAction)])]]
  let xfaStream := isSome xfa
    [("AcroForm", .dictionary [("Fields", .array []), ("XFA", .reference 10 0)])] []
    [.stream [] "<xdp/>".toUTF8]
  let xfaArray := isSome xfa
    [("AcroForm", .dictionary [("Fields", .array []), ("XFA", .array [.string "template".toUTF8, .reference 10 0])])] []
    [.stream [] "<template/>".toUTF8]
  clean && destOpen && uriOpen && renditionClean && emptyNames && emptyKids && nullXfa && cyclicNonJs
    && openDirect && openRenditionJs && openChained && catalogAA && nameTreeNames && nameTreeKids
    && outlineItemA && outlineChildRenditionJs
    && pageAA && nodeForward && nodeBack && nodesClean && annotA && annotAA && fieldA && kidFieldAA && xfaStream && xfaArray

/-- spec 070 FR16: a document whose fields, outline or actions never end, or are too many, stops at a limit and is not taken for one without scripts. -/
def fuel_exhaustion_stops_with_limit : Bool :=
  let repeatedPages := isLimit "pages in a document" [] []
    [pageDict [("AA", .dictionary [("O", jsAction)])]]
    (List.replicate 40 (.reference 3 0) ++ [.reference 10 0])
  let repeatedFields := isLimit "fields in a document"
    [("AcroForm", .dictionary [("Fields", .array (List.replicate 40 (.reference 10 0) ++ [.reference 11 0]))])]
    []
    [.dictionary [("T", .string "f".toUTF8)],
     .dictionary [("T", .string "btn".toUTF8), ("A", jsAction)]]
  let repeatedNext := isLimit "actions one after the other"
    [("OpenAction", .reference 10 0)]
    []
    [.dictionary [("S", .name "URI"), ("URI", .string "https://a.example/".toUTF8),
       ("Next", .array (List.replicate 40 (.reference 10 0) ++ [jsAction]))]]
  let deepNext := isLimit "actions one after the other"
    [("OpenAction", deepNextChain 40)]
    []
  let repeatedAnnotAction := isLimit "actions one after the other"
    []
    [("Annots", .array [.reference 10 0])]
    [.dictionary [("Type", .name "Annot"), ("Subtype", .name "Link"), ("A", .reference 11 0)],
     .dictionary [("S", .name "URI"), ("URI", .string "https://a.example/".toUTF8),
       ("Next", .array (List.replicate 40 (.reference 11 0) ++ [jsAction]))]]
  repeatedPages && repeatedFields && repeatedNext && deepNext && repeatedAnnotAction

/-- spec 070 FR16: `Session.opened` stops with `unsupported` for JavaScript or XFA unless `Viewer.runsScripts` / `Viewer.showsXfa` is set,
and shared `Next` chains across many annotations stay linear by reusing visited action references. -/
def session_opened_guards_scripts_and_xfa : Bool :=
  let viewer := SessionTest.viewer
  let jsDoc := fileOf [("OpenAction", jsAction)] []
  let xfaDoc := fileOf [("AcroForm", .dictionary [("Fields", .array []), ("XFA", .reference 10 0)])] [] [.stream [] "<xdp/>".toUTF8]
  let jsStopped := match jsDoc.map (Session.opened · viewer) with
    | some (.error (.unsupported "JavaScript (12.6.4.17)")) => true
    | _ => false
  let jsAllowed := match jsDoc.map (Session.opened · { viewer with runsScripts := true }) with
    | some (.ok _) => true
    | _ => false
  let xfaStopped := match xfaDoc.map (Session.opened · viewer) with
    | some (.error (.unsupported "XFA (Annex K)")) => true
    | _ => false
  let xfaAllowed := match xfaDoc.map (Session.opened · { viewer with showsXfa := true }) with
    | some (.ok _) => true
    | _ => false
  -- 10 annotations sharing a 5-step indirect `Next` chain (objects 10..14) stay clean and linear.
  let chain : List Object := [
    .dictionary [("S", .name "URI"), ("URI", .string "https://a.example/0".toUTF8), ("Next", .reference 11 0)],
    .dictionary [("S", .name "URI"), ("URI", .string "https://a.example/1".toUTF8), ("Next", .reference 12 0)],
    .dictionary [("S", .name "URI"), ("URI", .string "https://a.example/2".toUTF8), ("Next", .reference 13 0)],
    .dictionary [("S", .name "URI"), ("URI", .string "https://a.example/3".toUTF8), ("Next", .reference 14 0)],
    uriAction]
  let annots : List Object := List.replicate 10 (.dictionary [("Type", .name "Annot"), ("Subtype", .name "Link"), ("A", .reference 10 0)])
  let sharedClean := isNone [] [("Annots", .array annots)] chain
  jsStopped && jsAllowed && xfaStopped && xfaAllowed && sharedClean

#guard documents_with_javascript_or_xfa_stop_when_checked
#guard fuel_exhaustion_stops_with_limit
#guard session_opened_guards_scripts_and_xfa

end Pdf.JsXfaGuardTest
