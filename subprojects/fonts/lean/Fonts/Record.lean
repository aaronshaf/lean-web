import Fonts.Shape

/-!
# Records as the standard writes them

The standard gives each structure as a table of types and names. `record` says one the same way:

```
/-- Where a table is. -/
record TableRecord in "otff" "TableRecord" where
  tableTag : Tag
  checksum : uint32
  offset : Offset32
  length : uint32
```

It makes the structure `TableRecord`, its reader `TableRecord.read`, and `TableRecord.layout`: the rows as they are
written here, with the page and the caption they stand under in the standard. Every layout is compared with the rows
of the standard's own table, so a field that is missing, in the wrong place or of the wrong type is found.

What the standard says in prose is written after the type:

- `glyphIDs : uint16[count]` is an array. The number of elements may use the fields before it, and parameters of the
  record: `record Hmtx (numGlyphs numberOfHMetrics : Nat) in …`. None of it is read before it is asked for.
- `regionAxes : VariationRegion(axisCount)[regionCount]` is an array of records that have a parameter themselves.
- `axisSegmentMaps : each SegmentMaps[axisCount]` is an array whose elements say themselves how long they are. They
  are read one after the other.
- `peakTuple : Tuple(axisCount) if (hasPeak tupleIndex)` is there only when the condition holds.

A string is what the standard has in a place where it writes no name: `reserved₁ "(reserved)" : uint16` for the name,
`offsets : "Offset16 or Offset32" GvarOffset(flags)[n]` for the type.
-/

namespace Fonts

/-- What the standard says a structure is: the page, the caption of the table there, and its rows, each a type and
a name. -/
structure Layout where
  page : String
  caption : String
  rows : List (String × String)
deriving Repr, DecidableEq

/-! ## Reading fields -/

/-- The elements of an array that say themselves how long they are, and the offset after them. -/
def readEach {α : Type} (read : Bytes → Nat → Read (α × Nat)) (bytes : Bytes) (offset count : Nat) :
    Read (Array α × Nat) :=
  count.foldM (init := (Array.emptyWithCapacity (min count bytes.size), offset)) fun _ _ (all, offset) => do
    let (x, offset) ← read bytes offset
    return (all.push x, offset)

/-- A field that is there only when a condition holds, and the offset after it. -/
def readIf {α : Type} (condition : Prop) [Decidable condition] (read : Bytes → Nat → Read (α × Nat)) (bytes : Bytes)
    (offset : Nat) : Read (Option α × Nat) :=
  if condition then return (fun (x, offset) => (some x, offset)) (← read bytes offset) else return (none, offset)

/-- A value, and the offset after it. -/
def Shape.readThen {α : Type} (shape : Shape α) (bytes : Bytes) (offset : Nat) : Read (α × Nat) :=
  return (← shape.read bytes offset, offset + shape.size)

/-- An array, and the offset after it. -/
def Elems.readThen {α : Type} (shape : Shape α) (count : Nat) (bytes : Bytes) (offset : Nat) :
    Read (Elems α × Nat) :=
  return (← Elems.of shape bytes offset count, offset + count * shape.size)

/-! ## The command -/

/-- The type of a field: the name of a data type or of a record, its parameters in parentheses, the number of
elements of an array in brackets, `each` before it when the elements have different sizes, and `if` with the condition
under which the field is there. A string before all of it is the standard's text for the type. -/
syntax fieldType := (str)? (&"each ")? ident (noWs "(" term,+ ")")? (noWs "[" term "]")? (" if " "(" term ")")?

/-- One row of a record. A string after the name is the standard's text for the name. -/
syntax recordField := atomic((docComment)? ident (ppSpace str)? " : ") fieldType

/-- A structure of a font, written as the standard's table for it. -/
scoped syntax (name := recordCommand) (docComment)? "record " ident bracketedBinder* " in " str str " where"
  (ppIndent(ppLine recordField))* : command

namespace Record
open Lean

/-- The Lean type of a value of a data type or record of this name, and its shape. -/
def meaning (type : Ident) (args : Array Term) : MacroM (Term × Term) :=
  match type.getId with
  | `uint8 | `uint16 | `uint24 | `uint32 | `UFWORD | `Offset8 | `Offset16 | `Offset24 | `Offset32
  | `Version16Dot16 => return (← `(Nat), type)
  | `int8 | `int16 | `int32 | `Fixed | `FWORD | `F2DOT14 | `LONGDATETIME => return (← `(Int), type)
  | name => return (type, ← `($(mkIdentFrom type (name ++ `shape)) $args*))

/-- A piece of source text, as it was written. -/
def sourceText (s : Syntax) : String :=
  match s.getSubstring? (withLeading := false) (withTrailing := false) with
  | some t => t.toString
  | none => ""

/-- The names a record's parameters bind. -/
def binderNames (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) : MacroM (Array Ident) := do
  let mut names := #[]
  for binder in binders do
    match binder with
    | `(bracketedBinder| ($xs:ident* : $_)) => names := names ++ xs
    | _ => Macro.throwErrorAt binder "a parameter is written (name : Type)"
  return names

/-- Whether a term of this depth uses one of the names. -/
def mentions (names : Array Ident) : (depth : Nat) → Syntax → Bool
  | 0, _ => true
  | depth + 1, s =>
    (s.isIdent && names.any (·.getId = s.getId.getRoot)) || s.getArgs.any (mentions names depth)

macro_rules
  | `($[$doc:docComment]? record $name:ident $params:bracketedBinder* in $page:str $caption:str where
      $fields:recordField*) => do
    let mut docs : Array (Option (TSyntax `Lean.Parser.Command.docComment)) := #[]
    let mut ids : Array Ident := #[]
    let mut types : Array Term := #[]
    let mut rows : Array Term := #[]
    let mut size : Term ← `(0)
    let mut isFixed := true
    -- what reads the fields and goes on, from the last to the first
    let mut steps : Array (Term → MacroM Term) := #[]
    for field in fields do
      let `(recordField| $[$fieldDoc:docComment]? $id:ident $[$standard:str]? : $type:fieldType) := field
        | Macro.throwErrorAt field "a field is written name : type"
      let `(fieldType| $[$standardType:str]? $[each%$each?]? $typeName:ident$[($argsOf?,*)]?$[[$count?]]? $[if ($condition?)]?) := type
        | Macro.throwErrorAt type "a type is written name, name(parameters), name[count] or each name[count]"
      let args : Array Term := match argsOf? with
        | some a => a.getElems
        | none => #[]
      let (value, shape) ← meaning typeName args
      let nameText := match standard, count? with
        | some s, _ => s.getString
        | none, none => toString id.getId
        | none, some n => s!"{id.getId}[{sourceText n}]"
      let typeText := (standardType.map (·.getString)).getD (toString typeName.getId)
      rows := rows.push (← `(($(quote typeText), $(quote nameText))))
      if args.any (mentions ids 100 ·.raw) || (count?.map (mentions ids 100 ·.raw)).getD false || each?.isSome
          || condition?.isSome then
        isFixed := false
      let readerOf : MacroM Term := match each?, count? with
        | some _, some n =>
          `(fun bytes offset => readEach (fun bytes offset =>
            $(mkIdentFrom typeName (typeName.getId ++ `readThen)) $args* bytes offset) bytes offset $n)
        | some at_, none => Macro.throwErrorAt at_ "`each` is for an array"
        | none, some n => `(Elems.readThen $shape $n)
        | none, none => `(Shape.readThen $shape)
      let mut fieldValue := value
      match each?, count? with
      | some _, _ => fieldValue ← `(Array $value)
      | none, some n =>
        fieldValue ← `(Elems $value)
        size ← `($size + $n * Shape.size $shape)
      | none, none => size ← `($size + Shape.size $shape)
      match condition?, each?, count? with
      | some c, _, _ =>
        fieldValue ← `(Option $fieldValue)
        steps := steps.push fun body => do
          `(Except.bind (readIf $c $(← readerOf) bytes offset) fun ($id, offset) => $body)
      | none, some _, _ =>
        steps := steps.push fun body => do `(Except.bind ($(← readerOf) bytes offset) fun ($id, offset) => $body)
      | none, none, some n =>
        steps := steps.push fun body => `(Except.bind (Elems.of $shape bytes offset $n) fun $id =>
          let offset := offset + (Elems.count $id) * Shape.size $shape; $body)
      | none, none, none =>
        steps := steps.push fun body => `(Except.bind (Shape.read $shape bytes offset) fun $id =>
          let offset := offset + Shape.size $shape; $body)
      types := types.push fieldValue
      docs := docs.push fieldDoc
      ids := ids.push id
    let values : Array Term := ids.map fun id => ⟨id.raw⟩
    let mut body ← `(Except.ok ({ $[$ids:ident := $values:term],* }, offset))
    for step in steps.reverse do body ← step body
    let sub (s : Name) := mkIdentFrom name (name.getId ++ s)
    let args ← binderNames params
    let mut commands := #[]
    commands := commands.push (← `($[$doc:docComment]? structure $name where
      $[$[$docs:docComment]? $ids:ident : $types:term]*
      deriving Inhabited))
    commands := commands.push (← `(
      /-- The record at an offset, and the offset after it. -/
      def $(sub `readThen) $params:bracketedBinder* (bytes : Bytes) (offset : Nat := 0) : Read ($name × Nat) := $body))
    commands := commands.push (← `(
      /-- The record at an offset. -/
      def $(sub `read) $params:bracketedBinder* (bytes : Bytes) (offset : Nat := 0) : Read $name :=
        Except.map Prod.fst ($(sub `readThen) $args* bytes offset)))
    if isFixed then
      commands := commands.push (← `(
        /-- How the record is stored in an array. -/
        def $(sub `shape) $params:bracketedBinder* : Shape $name :=
          ⟨$size, fun bytes offset => $(sub `read) $args* bytes offset⟩))
    commands := commands.push (← `(
      /-- The rows as they are written here, for the comparison with the standard's. -/
      def $(sub `layout) : Layout := ⟨$page, $caption, [$rows,*]⟩))
    return mkNullNode commands

end Record

end Fonts
