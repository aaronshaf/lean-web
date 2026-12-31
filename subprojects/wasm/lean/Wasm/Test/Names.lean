import Wasm.Names.Text

/-!
# What is named in a module

Name sections and texts written here: every subsection, every reason why one is none, what does not fit its module, and every place where an annotation can stand or cannot (spec 016 FR17).
-/

namespace Wasm.Test.Names

open Extended

/-- What came of names. -/
inductive Came where
  | names (n : NameSection)
  | malformed (why : Malformed)
  | invalid (why : Wrong)
  | text (why : Text.Malformed)
deriving DecidableEq

def nm (s : String) : Name := s.toList

def letters (s : String) : List Byte := s.toUTF8.data.toList

/-- What a name section with these bytes behind its own name says of the module that a text has. -/
def ofBytes (text : String) (bs : List Byte) : Came := match Text.parse text with
  | .error e => .text e.why
  | .ok m => match ofContents m ⟨(0x04 :: letters "name" ++ bs).toArray⟩ with
    | .ok n => .names n
    | .error (.malformed why _) => .malformed why
    | .error (.invalid why) => .invalid why

/-- What the annotations of a text say, and its identifiers with `ids`. -/
def ofText (text : String) (ids : Bool := false) : Came := match Extended.ofText text.toList {} ids with
  | .ok (_, n) => .names n
  | .error e => .text e.why

/-! ## The binary format -/

/-- A module that has one of each kind. -/
def all : String := "(type (struct (field i32))) (type $t (func (param i32))) (func (local i32) block end) (table 1 funcref) (memory 1) (global i32 (i32.const 0)) (elem (i32.const 0) func 0) (data (i32.const 0) \"x\") (tag (type $t))"

/-- spec 016 FR17: each of the 14 subsections says its part, all in one section. -/
def every_subsection_of_names_is_read : Bool :=
  ofBytes all ([0, 2, 1] ++ letters "M" ++ [1, 4, 1, 0, 1] ++ letters "f" ++ [2, 6, 1, 0, 1, 0, 1] ++ letters "l" ++ [3, 6, 1, 0, 1, 0, 1] ++ letters "a" ++ [4, 9, 2, 0, 2] ++ letters "T0" ++ [1, 2] ++ letters "T1" ++
    [5, 4, 1, 0, 1] ++ letters "t" ++ [6, 4, 1, 0, 1] ++ letters "m" ++ [7, 4, 1, 0, 1] ++ letters "g" ++ [8, 4, 1, 0, 1] ++ letters "e" ++ [9, 4, 1, 0, 1] ++ letters "d" ++ [10, 6, 1, 0, 1, 0, 1] ++ letters "x" ++
    [11, 4, 1, 0, 1] ++ letters "o" ++ [12, 6, 1, 1, 1, 0, 1] ++ letters "p" ++ [13, 6, 1, 0, 1, 0, 1] ++ letters "c") =
    .names {
      module := some (nm "M"), functions := some [(0, nm "f")], locals := some [(0, [(0, nm "l")])], labels := some [(0, [(0, nm "a")])], types := some [(0, nm "T0"), (1, nm "T1")],
      tables := some [(0, nm "t")], memories := some [(0, nm "m")], globals := some [(0, nm "g")], elems := some [(0, nm "e")], datas := some [(0, nm "d")], fields := some [(0, [(0, nm "x")])],
      tags := some [(0, nm "o")], parameters := some [(1, [(0, nm "p")])], tagParameters := some [(0, [(0, nm "c")])] } ∧
  -- A section without subsections, empty maps, an empty name and equal names are fine.
  ofBytes "" [] = .names {} ∧ ofBytes "" [1, 1, 0] = .names { functions := some [] } ∧ ofBytes "(func)" [2, 3, 1, 0, 0] = .names { locals := some [(0, [])] } ∧
  ofBytes "(func)" [1, 3, 1, 0, 0] = .names { functions := some [(0, [])] } ∧
  ofBytes "(func) (func)" ([1, 7, 2, 0, 1] ++ letters "a" ++ [1, 1] ++ letters "a") = .names { functions := some [(0, nm "a"), (1, nm "a")] }

#guard every_subsection_of_names_is_read

/-- spec 016 FR12, FR17: why bytes are no name section. -/
def name_sections_are_refused_for_a_reason : Bool :=
  -- A smaller number behind a larger one, the same one twice, one that is none, and a byte behind the last subsection.
  ofBytes "(func)" ([1, 4, 1, 0, 1] ++ letters "f" ++ [0, 2, 1] ++ letters "M") = .malformed .nameSubsection ∧
  ofBytes "(func)" ([1, 4, 1, 0, 1] ++ letters "f" ++ [1, 4, 1, 0, 1] ++ letters "g") = .malformed .nameSubsection ∧
  ofBytes "" ([14, 2, 1] ++ letters "x") = .malformed .nameSubsection ∧ ofBytes "(func)" ([1, 4, 1, 0, 1] ++ letters "f" ++ [0xFF]) = .malformed .nameSubsection ∧
  -- A name, and a number of names, that go beyond the end of the subsection, whether or not more bytes follow.
  ofBytes "(func)" ([1, 4, 1, 0, 3] ++ letters "f") = .malformed .sectionEnd ∧ ofBytes "(func)" ([1, 4, 1, 0, 3] ++ letters "f" ++ [2, 1, 0]) = .malformed .sectionEnd ∧
  ofBytes "(func)" ([1, 4, 2, 0, 1] ++ letters "f") = .malformed .sectionEnd ∧
  -- A subsection beyond the end of the section, and bytes that are left in one.
  ofBytes "(func)" ([1, 9, 1, 0, 1] ++ letters "f") = .malformed .lengthOutOfBounds ∧ ofBytes "(func)" ([1, 5, 1, 0, 1] ++ letters "f" ++ [0]) = .malformed .sectionSize ∧
  ofBytes "(func)" [1, 4, 1, 0, 1, 0xFF] = .malformed .utf8 ∧
  -- Indices that are there twice or go down, outside and inside.
  ofBytes "(func)" ([1, 7, 2, 0, 1] ++ letters "a" ++ [0, 1] ++ letters "b") = .malformed .nameTwice ∧ ofBytes "(func) (func)" ([1, 7, 2, 1, 1] ++ letters "b" ++ [0, 1] ++ letters "a") = .malformed .nameOrder ∧
  ofBytes "(func)" [2, 5, 2, 0, 0, 0, 0] = .malformed .nameMapTwice ∧ ofBytes "(func) (func)" [2, 5, 2, 1, 0, 0, 0] = .malformed .nameMapOrder ∧
  ofBytes "(func (local i32 i32))" ([2, 9, 1, 0, 2, 0, 1] ++ letters "a" ++ [0, 1] ++ letters "b") = .malformed .nameTwice ∧
  ofBytes "(func (local i32 i32))" ([2, 9, 1, 0, 2, 1, 1] ++ letters "b" ++ [0, 1] ++ letters "a") = .malformed .nameOrder

#guard name_sections_are_refused_for_a_reason

/-- One name for the thing with this index, in a subsection of one map or of grouped ones. -/
def one (subsection : Byte) (x : Byte) : List Byte := [subsection, 3, 1, x, 0]
def inner (subsection : Byte) (x y : Byte) : List Byte := [subsection, 5, 1, x, 1, y, 0]

/-- spec 016 FR17: a name for something that the module does not have. Imports come before what is defined. -/
def names_fit_their_module : Bool :=
  ofBytes "(import \"m\" \"f\" (func)) (func)" (one 1 1) = .names { functions := some [(1, [])] } ∧ ofBytes "(import \"m\" \"f\" (func)) (func)" (one 1 2) = .invalid (.index "function" 2) ∧
  ofBytes "(import \"m\" \"t\" (table 1 funcref)) (table 1 funcref)" (one 5 1) = .names { tables := some [(1, [])] } ∧ ofBytes "(import \"m\" \"t\" (table 1 funcref)) (table 1 funcref)" (one 5 2) = .invalid (.index "table" 2) ∧
  ofBytes "(import \"m\" \"m\" (memory 1)) (memory 1)" (one 6 2) = .invalid (.index "memory" 2) ∧ ofBytes "(import \"m\" \"g\" (global i32)) (global i32 (i32.const 0))" (one 7 2) = .invalid (.index "global" 2) ∧
  ofBytes "(import \"m\" \"e\" (tag)) (tag)" (one 11 2) = .invalid (.index "tag" 2) ∧ ofBytes "(type (func))" (one 4 1) = .invalid (.index "type" 1) ∧
  ofBytes "(func $f) (elem func $f)" (one 8 1) = .invalid (.index "element segment" 1) ∧ ofBytes "(data \"x\")" (one 9 1) = .invalid (.index "data segment" 1) ∧
  -- Locals begin with the parameters, also of an imported function. That one has no labels.
  ofBytes "(import \"m\" \"f\" (func (param i32)))" (inner 2 0 0) = .names { locals := some [(0, [(0, [])])] } ∧ ofBytes "(func (param i32) (local i64))" (inner 2 0 1) = .names { locals := some [(0, [(1, [])])] } ∧
  ofBytes "(func (param i32) (local i64))" (inner 2 0 2) = .invalid (.inner "local" 2 "function" 0) ∧ ofBytes "(func)" (inner 2 1 0) = .invalid (.index "function" 1) ∧
  ofBytes "(func block end)" (inner 3 0 1) = .invalid (.inner "label" 1 "function" 0) ∧ ofBytes "(import \"m\" \"f\" (func))" (inner 3 0 0) = .invalid (.inner "label" 0 "function" 0) ∧
  -- Fields are of structures, parameters of function types.
  ofBytes "(type (struct (field i32)))" (inner 10 0 1) = .invalid (.inner "field" 1 "type" 0) ∧ ofBytes "(type (func))" (inner 10 0 0) = .invalid (.noStructure 0) ∧
  ofBytes "(type (func (param i32)))" (inner 12 0 1) = .invalid (.inner "parameter" 1 "type" 0) ∧ ofBytes "(type (struct (field i32)))" (inner 12 0 0) = .invalid (.noFunctionType 0) ∧
  ofBytes "(type (func))" (inner 12 1 0) = .invalid (.index "type" 1) ∧ ofBytes "(tag (param i32))" (inner 13 0 1) = .invalid (.inner "parameter" 1 "tag" 0) ∧ ofBytes "(tag)" (inner 13 1 0) = .invalid (.index "tag" 1)

#guard names_fit_their_module

/-- spec 016 FR17: "Labels are indexed in the order they appear in the function body", which has every structured instruction, and a loop's label has the parameters of its type. -/
def labels_of_a_function_are_counted : Bool :=
  let types (text : String) : Option (List ResultType) := match Text.parse text with
    | .ok m => (functions m).head?.map fun (tu, f?) => (bodyContext (moduleContext m) tu f?).FUNCLABELS
    | .error _ => none
  types "(type $t (func (param i32) (result i64))) (func (block (result i32) (i32.const 1)) (loop (type $t) (drop) (i64.const 0)) (drop))" = some [[.I32], [.I32]] ∧
  types "(func (block (result f32) (loop (result f64) (f64.const 0)) (drop) (f32.const 0)) (drop) (if (i32.const 0) (then (block)) (else (loop))) (try_table (result i64) (i64.const 1)) (drop))" =
    some [[.F32], [], [], [], [], [.I64]] ∧
  types "(func (result i32) (i32.const 0))" = some []

#guard labels_of_a_function_are_counted

/-! ## The text format -/

/-- spec 016 FR17: an annotation on everything that can have an identifier, in definitions and in imports. -/
def everything_can_have_a_name_annotation : Bool :=
  ofText "(module $m (@name \"M\") (type $t (@name \"T\") (func (param (@name \"p\") i32) (param $q (@name \"q\") i64))) (type (sub (struct (field (@name \"x\") i32) (field i32 i32) (field $y (@name \"y\") i64))))
    (import \"m\" \"f\" (func (@name \"f\") (param (@name \"a\") i32))) (func $g (@name \"g\") (import \"m\" \"g\")) (import \"m\" \"t\" (table (@name \"t\") 1 funcref)) (import \"m\" \"m\" (memory (@name \"m\") 1))
    (import \"m\" \"g\" (global (@name \"g\") i32)) (import \"m\" \"e\" (tag (@name \"e\") (param (@name \"c\") i32)))
    (func (type $t) (local i32) (local $l (@name \"l\") i32) block (@name \"b\") loop $k (@name \"k\") end end) (table (@name \"u\") (export \"u\") funcref (elem $g)) (memory (@name \"n\") (data \"x\"))
    (global (@name \"h\") i32 (i32.const 0)) (elem (@name \"s\") func $g) (data (@name \"d\") \"x\") (tag (@name \"o\")))" =
    .names {
      module := some (nm "M"), functions := some [(0, nm "f"), (1, nm "g")], locals := some [(0, [(0, nm "a")]), (2, [(3, nm "l")])], labels := some [(2, [(0, nm "b"), (1, nm "k")])], types := some [(0, nm "T")],
      tables := some [(0, nm "t"), (1, nm "u")], memories := some [(0, nm "m"), (1, nm "n")], globals := some [(0, nm "g"), (1, nm "h")], elems := some [(1, nm "s")], datas := some [(1, nm "d")],
      fields := some [(1, [(0, nm "x"), (3, nm "y")])], tags := some [(0, nm "e"), (1, nm "o")], parameters := some [(0, [(0, nm "p"), (1, nm "q")])], tagParameters := some [(0, [(0, nm "c")])] } ∧
  -- What is folded into an `if` comes before it, as it does when it is written out.
  ofText "(func (if (@name \"b\") (block (@name \"a\") (result i32) (i32.const 1)) (then (loop (@name \"c\")))))" = ofText "(func block (@name \"a\") (result i32) i32.const 1 end if (@name \"b\") loop (@name \"c\") end end)" ∧
  ofText "(func (if (@name \"b\") (block (@name \"a\") (result i32) (i32.const 1)) (then)))" = .names { labels := some [(0, [(0, nm "a"), (1, nm "b")])] } ∧
  -- "The annotation takes precedence over the identifier": without one, an identifier can be shown as the name.
  ofText "(func $f (@name \"λ\") (param $x i32)) (func $g)" (ids := true) = .names { functions := some [(0, nm "λ"), (1, nm "g")], locals := some [(0, [(0, nm "x")])] } ∧
  ofText "(func $f (param $x i32))" = .names {} ∧
  -- Other annotations are nobody's names.
  ofText "(func (@other (@name \"x\") $y) (@name \"f\"))" = .names { functions := some [(0, nm "f")] }

#guard everything_can_have_a_name_annotation

/-- spec 016 FR12, FR17: where an annotation cannot stand, and what is none. The text is a module nevertheless. -/
def name_annotations_are_refused_for_a_reason : Bool :=
  let refused (text : String) (why : Text.Malformed) : Bool := ofText text = .text why ∧ (Text.parse text).toOption.isSome
  -- Two for one thing, and one for several.
  refused "(module (@name \"a\") (@name \"b\"))" (.severalNames "module") ∧ refused "(func (@name \"a\") (@name \"b\"))" (.severalNames "function") ∧ refused "(func (local (@name \"a\") (@name \"b\") i32))" (.severalNames "local") ∧
  refused "(func block (@name \"a\") (@name \"b\") end)" (.severalNames "label") ∧ refused "(func (local (@name \"a\") i32 i64))" (.severalDeclared "local") ∧
  refused "(type (struct (field (@name \"a\") i32 i64)))" (.severalDeclared "field") ∧ refused "(type (func (param (@name \"a\") i32 i64)))" (.severalDeclared "parameter") ∧
  -- In front of the identifier or the keyword, and behind anything else.
  refused "(func (@name \"f\") $f)" .misplacedName ∧ refused "(func block (@name \"b\") $b end)" .misplacedName ∧ refused "((@name \"f\") func)" .misplacedName ∧ refused "(type (struct ((@name \"f\") field i32)))" .misplacedName ∧
  refused "(func (export \"f\") (@name \"f\"))" .misplacedName ∧ refused "(table 1 (@name \"t\") funcref)" .misplacedName ∧ refused "(import \"m\" (@name \"f\") \"f\" (func))" .misplacedName ∧
  refused "(func (local i32) (@name \"l\") (local i64))" .misplacedName ∧ refused "(type (func (param i32) (@name \"t\") (result i32)))" .misplacedName ∧ refused "(func) (@name \"m\")" .misplacedName ∧
  refused "(func $f) (start $f (@name \"m\"))" .misplacedName ∧ refused "(memory 1) (data (i32.const 0) (@name \"d\") \"x\")" .misplacedName ∧
  -- A branch and an `end` name a label, and bind none.
  refused "(func block $b br $b (@name \"b\") end)" .misplacedName ∧ refused "(func block $b end $b (@name \"b\"))" .misplacedName ∧
  -- "Only in places where identifiers are allowed (that is, excluding block types and `call_indirect`)."
  refused "(func (i32.const 1) (block (param (@name \"p\") i32) (drop)))" .parameterName ∧ refused "(table 1 funcref) (func (call_indirect (param (@name \"p\") i32) (i32.const 7) (i32.const 0)))" .parameterName ∧
  -- Exactly one string, which is a name.
  refused "(module (@name))" .nameExpected ∧ refused "(module (@name 1))" .nameExpected ∧ refused "(module (@name \"a\" \"b\"))" (.unexpectedToken "\"b\"") ∧ refused "(module (@name \"\\ff\"))" .utf8

#guard name_annotations_are_refused_for_a_reason

end Wasm.Test.Names
