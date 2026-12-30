import Images.Gen.Gif.Blocks
import Images.Gen.Gif.Interlace
import Images.Gen.Gif.Order

/-!
# A GIF file as its blocks (GIF89a §11 to §27, appendix B)

A file is a header, the logical screen with its color table, and then blocks up to the trailer: images, texts, and extensions, each with its label. `Stream.layout` is the grammar of appendix B with bytes: it reads
exactly the files that it writes. A block with a label that nobody knows is no part of the grammar, and is here all the same, for §12 says how a decoder goes past it.
-/

namespace Images.Gif

open Raster
open Images.Gen.Gif (Header LogicalScreenDescriptor ImageDescriptor GraphicControlExtension PlainTextExtension CommentExtension ApplicationExtension BlockKind extensionIntroducer)

/-- A color of a table: red, green and blue, in this order (appendix D). -/
structure Color where
  red : Nat
  green : Nat
  blue : Nat
deriving Repr, DecidableEq, Inhabited

/-- Its bytes. -/
def Color.layout : Layout .own Color := .map (.pair (.number 1) <| .pair (.number 1) <| .number 1) (fun (red, green, blue) => ⟨red, green, blue⟩) fun x => (x.red, x.green, x.blue)

abbrev ColorTable := Array Color

/-- How many colors a table has by the number that a descriptor says: 2 to the number and 1, so that it has `3 × 2^(size + 1)` bytes (§18, §19, §21). -/
def entries (size : Nat) : Nat := 2 ^ (size + 1)

/-- A color table that is there or not, by the flag of its descriptor. -/
def tableIf (flag : Bool) (size : Nat) : Layout .own (Option ColorTable) :=
  match flag with
  | true => .case (.array (entries size) Color.layout) some id
  | false => .case .nothing (fun _ => none) (fun x => match x with | none => some () | some _ => none)

/-- An image by its descriptor, its color table, and its values, packed with LZW (§20 to §22). -/
structure Image where
  descriptor : ImageDescriptor
  colors : Option ColorTable
  /-- The LZW minimum code size. -/
  codeSize : Nat
  /-- The codes, in their sub-blocks. -/
  codes : Array ByteArray
deriving Repr, DecidableEq, Inhabited

/-- Its bytes, behind the label of the descriptor. -/
def Image.layout : Layout .own Image :=
  .map (.andThen ImageDescriptor.layout fun d => .pair (tableIf d.localColorTableFlag d.sizeOfLocalColorTable) <| .pair (.number 1) subBlocks)
    (fun (descriptor, colors, codeSize, codes) => ⟨descriptor, colors, codeSize, codes⟩) fun x => (x.descriptor, x.colors, x.codeSize, x.codes)

/-- A block behind the logical screen. -/
inductive Block where
  | image (own : Image)
  | control (own : GraphicControlExtension)
  | text (own : PlainTextExtension)
  | comment (own : CommentExtension)
  | application (own : ApplicationExtension)
  /-- An extension with another label, and its sub-blocks. -/
  | other (label : Nat) (data : Array ByteArray)
deriving Repr, DecidableEq, Inhabited

/-- The block by its name in the grammar, if it is one of these. -/
def Block.known? : Block → Option Images.Gen.Gif.Block
  | .image _ => some .imageDescriptor
  | .control _ => some .graphicControlExtension
  | .text _ => some .plainTextExtension
  | .comment _ => some .commentExtension
  | .application _ => some .applicationExtension
  | .other .. => none

/-- The number of a label, 0 without one. -/
def labelOf (block : Images.Gen.Gif.Block) : Nat := block.label?.getD 0

/-- The label of a block. That of an extension stands behind the byte with which all of them begin. -/
def Block.label : Block → Nat
  | .image _ => labelOf .imageDescriptor
  | .control _ => labelOf .graphicControlExtension
  | .text _ => labelOf .plainTextExtension
  | .comment _ => labelOf .commentExtension
  | .application _ => labelOf .applicationExtension
  | .other label _ => label

/-- What a block is there for: it draws something, it says something about the next one that does, or a decoder can go past it (§12). -/
def Block.kind (b : Block) : BlockKind := .of b.label

/-- The byte with which a block begins. -/
def Block.first : Block → Nat
  | .image _ => labelOf .imageDescriptor
  | _ => extensionIntroducer

/-- An extension behind its label. One that nobody knows is a label and sub-blocks, for so all of them can be read. -/
def Block.extension (label : Nat) : Layout .own Block :=
  if label = labelOf .graphicControlExtension then .case GraphicControlExtension.layout .control fun | .control x => some x | _ => none
  else if label = labelOf .plainTextExtension then .case PlainTextExtension.layout .text fun | .text x => some x | _ => none
  else if label = labelOf .commentExtension then .case CommentExtension.layout .comment fun | .comment x => some x | _ => none
  else if label = labelOf .applicationExtension then .case ApplicationExtension.layout .application fun | .application x => some x | _ => none
  else .case subBlocks (.other label) (fun | .other own x => if own = label then some x else none | _ => none) (by intro a; simp only [↓reduceIte]) (by
    intro b a h
    cases b with
    | other own x =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | _ => cases h)

private theorem back_of_case {α β : Type} {e : Extent} {l : Layout e α} {to : α → β} {back : β → Option α} {h1 : ∀ a, back (to a) = some a}
    {h2 : ∀ b a, back b = some a → to a = b} {b : β} (h : (Layout.case l to back h1 h2).fits b) : ∃ a, to a = b := by
  obtain ⟨a, ha, -⟩ := (Option.any_eq_true ..).1 h
  exact ⟨a, h2 b a ha⟩

/-- An extension has the label by which it was read, and begins as all of them do. -/
theorem label_of_extension (label : Nat) (x : Block) (h : (Block.extension label).fits x) : x.label = label ∧ x.first = extensionIntroducer := by
  unfold Block.extension at h
  repeat' split at h
  all_goals
    obtain ⟨a, rfl⟩ := back_of_case h
    exact ⟨by first | rfl | (symm; assumption), rfl⟩

/-- A block by its first byte: an image, or an extension. -/
def Block.layout : Layout .own Block :=
  .counted (.number 1) (fun first =>
    if first = labelOf .imageDescriptor then .case Image.layout .image fun | .image x => some x | _ => none
    else if first = extensionIntroducer then .counted (.number 1) Block.extension Block.label fun label x h => (label_of_extension label x h).1
    else .never) Block.first (by
      intro first x h
      split at h
      · obtain ⟨a, rfl⟩ := back_of_case h
        symm; assumption
      · split at h
        · rename_i hf
          rw [hf]
          exact (label_of_extension x.label x (Bool.and_eq_true_iff.1 h).2).2
        · cases h)

def v87 : ByteArray := "87a".toUTF8
def v89 : ByteArray := "89a".toUTF8

/-- A whole file. One that is made anew has the earliest version, and `Stream.write` gives it a later one when a block needs that. -/
structure Stream where
  header : Header := { version := v87 }
  screen : LogicalScreenDescriptor
  colors : Option ColorTable
  blocks : Array Block
deriving Repr, DecidableEq, Inhabited

/-- Its bytes, up to the trailer. `Raster.Layout.of_iff` says that the bytes which it takes are exactly the ones that it writes. -/
def Stream.layout : Layout .own Stream :=
  .map (.pair Header.layout <| .andThen (.andThen LogicalScreenDescriptor.layout fun d => tableIf d.globalColorTableFlag d.sizeOfGlobalColorTable) fun _ => .upTo (labelOf .trailer).toUInt8 Block.layout)
    (fun (header, (screen, colors), blocks) => ⟨header, screen, colors, blocks⟩) fun x => (x.header, (x.screen, x.colors), x.blocks)

/-! ## The grammar of appendix B -/

open Images.Gen.Gif (Phrase grammar)

/-- What is left behind any number of times something, from what is left behind the times so far (`open_`), in front of `out`. -/
def leftOfMany (one : List Images.Gen.Gif.Block → List (List Images.Gen.Gif.Block)) : (fuel : Nat) → (open_ out : List (List Images.Gen.Gif.Block)) → List (List Images.Gen.Gif.Block)
  | 0, _, out => out
  | fuel + 1, open_, out => match open_.flatMap one with
    | [] => out
    | next => leftOfMany one fuel next (next ++ out)

/-- What can be left of some blocks behind those that a phrase takes. -/
def leftOf : (fuel : Nat) → Phrase → List Images.Gen.Gif.Block → List (List Images.Gen.Gif.Block)
  | 0, _, _ => []
  | fuel + 1, phrase, all => match phrase with
    | .block own => match all with
      | first :: rest => if first = own then [rest] else []
      | [] => []
    | .rule name => match grammar.lookup name with
      | some own => leftOf fuel own all
      | none => []
    | .optional own => leftOf fuel own all ++ [all]
    | .many own => leftOfMany (leftOf fuel own) all.length [all] [all]
    | .all parts => parts.foldl (fun open_ part => open_.flatMap (leftOf fuel part)) [all]
    | .one sides => sides.flatMap fun side => leftOf fuel side all

/-- The blocks of a file by their names, but for those that a decoder goes past: they can stand between all others (§12, §23, §24), and in the grammar they cannot stand between a control and what it is for. -/
def Stream.names (s : Stream) : List Images.Gen.Gif.Block :=
  let of (b : Block) : List Images.Gen.Gif.Block := match b with
    | .image x => .imageDescriptor :: (if x.colors.isSome then [.localColorTable] else []) ++ [.imageData]
    | _ => if b.kind = .specialPurpose then [] else b.known?.toList
  [.header, .logicalScreenDescriptor] ++ (if s.colors.isSome then [.globalColorTable] else []) ++ s.blocks.toList.flatMap of ++ [.trailer]

/-- Whether the blocks of a file stand in the order of the grammar: every control is right in front of something that draws. The rules lead to one another less than 20 deep. -/
def Stream.isInOrder (s : Stream) : Bool := (leftOf 20 (.rule "gifDataStream") s.names).any (·.isEmpty)

end Images.Gif
