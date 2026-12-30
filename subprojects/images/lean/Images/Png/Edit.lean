import Images.Png.Datastream

/-!
# Changing a datastream (PNG 3 §5.4, §14)

"To allow new chunk types to be added to PNG, it is necessary to establish rules about the ordering requirements for all chunk types. Otherwise a PNG editor does
not know what to do when it encounters an unknown chunk." (§14.2) An editor is a "process or device that creates a modification of an existing PNG datastream, preserving unmodified
ancillary information wherever possible, and obeying the chunk ordering rules, even for unknown chunk types." (§3) Here is which chunks an editor may copy, and where it may put them. "To
prevent this type of problem while allowing for future extension, constraints are placed on both the behavior of PNG editors and the allowed ordering requirements for chunks." (§14.2)
-/

namespace Images.Png

open Images.Gen.Png

/-- Whether a chunk is critical. Its type says so also to those who do not know it. -/
def isCritical (chunk : Chunk) : Bool := !ancillaryBit chunk.chunkType

/-- Why an editor cannot copy a chunk that it does not know. -/
inductive Refusal where
  /-- "PNG editors shall terminate on encountering an unrecognized critical chunk type, because there is no way to be certain that a valid datastream will result from
  modifying a datastream containing such a chunk. (Simply discarding the chunk is not good enough, because it might have unknown implications for the interpretation of other chunks.)"
  (§14.2) -/
  | terminate
  /-- "If the program has made any changes to critical chunks, including addition, modification, deletion, or reordering of critical chunks, then unrecognized unsafe
  chunks shall not be copied to the output PNG datastream." (§14.2) -/
  | drop
deriving Repr, DecidableEq

/-- Whether an editor may copy a chunk that it does not know, by whether it has changed critical chunks. "The safe-to-copy bit defines the proper handling of
unrecognized chunks in a datastream that is being modified." (§14.2) "If a chunk's safe-to-copy bit is 1, the chunk may be copied to a modified PNG datastream whether
or not the PNG editor recognizes the chunk type, and regardless of the extent of the datastream modifications." (§14.2) "If a chunk's safe-to-copy bit is 0, it
indicates that the chunk depends on the image data." (§14.2) "A PNG editor is always allowed to copy all unrecognized ancillary chunks if it has only added, deleted, modified, or
reordered ancillary chunks." (§14.2) "The safe/unsafe mechanism is intended for use with ancillary chunks. The safe-to-copy bit will always be 0 for critical chunks." (§14.2) "It
properly processes the safe-to-copy bit information and preserves unknown chunks when the safe-to-copy rules permit it." (§15.3.4) -/
def copyUnknown (hasChangedCritical : Bool) (chunk : Chunk) : Except Refusal Chunk :=
  if isCritical chunk then .error .terminate
  else if hasChangedCritical && !safeToCopyBit chunk.chunkType then .error .drop
  else .ok chunk

/-- Between which critical chunks an ancillary one stands: how many stand before it. -/
def criticalBefore (chunks : List Chunk) (i : Nat) : Nat := (chunks.take i).countP isCritical

/-- Whether image data stand before a chunk. -/
def isAfterData (chunks : List Chunk) (i : Nat) : Bool := (chunks.take i).any fun chunk => chunk.chunkType = ChunkType.IDAT.bytes

/-- Whether an editor may put an ancillary chunk that it does not know from the place `i` of a datastream to the place `j` of another one. "When copying an unknown
unsafe-to-copy ancillary chunk, a PNG editor shall not move the chunk relative to any critical chunk. It may relocate the chunk freely relative to other ancillary
chunks that occur between the same pair of critical chunks. (This is well defined since the editor shall not add, delete, modify, or reorder critical chunks if it is
preserving unknown unsafe-to-copy chunks.)" (§14.2) "When copying an unknown safe-to-copy ancillary chunk, a PNG editor shall not move the chunk from before IDAT to
after IDAT or vice versa. (This is well defined because IDAT is always present.) Any other reordering is permitted." (§14.2) "When copying a known ancillary chunk type, an editor need only
honour the specific chunk ordering rules that exist for that chunk type. However, it may always choose to apply the above general rules instead." (§14.2) Those rules are what `Rule.holds` is for. -/
def mayMove (input output : List Chunk) (i j : Nat) : Bool :=
  match input[i]? with
  | none => false
  | some chunk =>
    if safeToCopyBit chunk.chunkType then isAfterData input i = isAfterData output j else criticalBefore input i = criticalBefore output j

/-- Whether a rule of table 7 is one that ancillary chunks may have. "Instead, PNG requires ancillary chunks not to have ordering restrictions like this." (§14.2) "The strictest ordering rules for an ancillary chunk type are:" (§14.3.2) "Unsafe-to-copy chunks may
have ordering requirements relative to critical chunks." (§14.3.2) "Safe-to-copy chunks may have ordering requirements relative to IDAT." (§14.3.2) "This implies that it is not
permissible for ancillary chunks to depend on other ancillary chunks." (§14.2) That one of `iCCP` and `sRGB` should be there without the other says nothing of their
order. -/
def Constraint.isAllowed (type : ChunkType) : Constraint ChunkType → Bool
  | .before others | .after others =>
    others.all fun other => if safeToCopyBit type.bytes then other = .IDAT else !ancillaryBit other.bytes
  | .atMostOneBefore other => other = .IDAT
  | .notWith _ => true
  | .first | .last | .consecutive => false

/-- Which chunks of a datastream an editor keeps that knows some types, when it changes critical chunks or not. "(Of course, if the program does recognize the chunk, it can choose to
output an appropriately modified version.)" (§14.2) "Since the sPLT chunk is an ancillary chunk, a PNG
editor may add or modify suggested palettes without being forced to discard unknown unsafe-to-copy chunks." (§12.5) `none` when it has to stop. -/
def kept (isKnown : ChunkType → Bool) (hasChangedCritical : Bool) (chunks : List Chunk) : Option (List Chunk) :=
  chunks.foldrM (init := []) fun chunk rest =>
    if (ChunkType.of? chunk.chunkType).any isKnown then some (chunk :: rest)
    else match copyUnknown hasChangedCritical chunk with
      | .ok chunk => some (chunk :: rest)
      | .error .drop => some rest
      | .error .terminate => none

/-- The chunks of an animation in the order of their sequence numbers, each kind of place as it is: "Decoders shall treat out-of-order APNG chunks as an error. APNG-aware PNG editors should
restore them to correct order, using the sequence numbers." (§13.1) -/
def inSequence (chunks : List ChunkData) : List ChunkData :=
  let number? : ChunkData → Option Nat
    | .fcTL x => some x.sequence_number
    | .fdAT x => some x.sequence_number
    | _ => none
  go number? chunks ((chunks.filter fun chunk => (number? chunk).isSome).mergeSort fun a b => (number? a).getD 0 ≤ (number? b).getD 0)
where
  /-- The numbered chunks are taken from the second list, one after the other. -/
  go (number? : ChunkData → Option Nat) : List ChunkData → List ChunkData → List ChunkData
    | [], _ => []
    | chunk :: rest, sorted => match number? chunk, sorted with
      | some _, own :: others => own :: go number? rest others
      | _, sorted => chunk :: go number? rest sorted

end Images.Png
