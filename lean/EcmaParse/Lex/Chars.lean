import EcmaParse.Grammar.Correct
import EcmaParse.Engine.Exact

/-!
# Source text as code points

Source text comes as UTF-16 code units, and is read as code points (§11.1): a surrogate pair is one
code point, and a surrogate without its partner is a code point by itself. Positions are offsets in
code units (spec 015 FR8).

`lexReading` says when a code point is an instance of a terminal of the lexical grammar, and when a
restriction holds.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- A code point of the source, with its span. -/
structure Ch where
  start : Nat
  stop  : Nat
  cp    : Nat
deriving DecidableEq, Repr, Inhabited

/-- The sets of code points that the standard takes from Unicode. -/
structure Unicode where
  idStart        : Nat → Bool
  idContinue     : Nat → Bool
  spaceSeparator : Nat → Bool

/-- “A code unit … in the inclusive interval from 0xD800 to 0xDBFF is a leading surrogate” (§6.1.4). -/
def isLeading (u : Nat) : Bool := Nat.ble 0xD800 u && Nat.ble u 0xDBFF
/-- “… from 0xDC00 to 0xDFFF is a trailing surrogate” (§6.1.4). -/
def isTrailing (u : Nat) : Bool := Nat.ble 0xDC00 u && Nat.ble u 0xDFFF

/-- StringToCodePoints (§11.1.5), with the offset of each code point; `pos` is where the units
start. -/
def decode (pos : Nat) : List Nat → List Ch
  | [] => []
  | [u] => [⟨pos, pos + 1, u⟩]
  | u :: v :: us =>
    if isLeading u && isTrailing v then
      -- UTF16SurrogatePairToCodePoint (§11.1.3)
      ⟨pos, pos + 2, (u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000⟩ :: decode (pos + 2) us
    else ⟨pos, pos + 1, u⟩ :: decode (pos + 1) (v :: us)

namespace Elem

/-- Is the code point `c` an instance of a terminal of the lexical grammar? -/
def holds (U : Unicode) (c : Nat) : Elem → Bool
  | .char d => Nat.beq c d
  | .cls .anyCodePoint => true
  | .cls .idStart => U.idStart c
  | .cls .idContinue => U.idContinue c
  | .cls .spaceSeparator => U.spaceSeparator c
  | .cls (.interval lo hi) => Nat.ble lo c && Nat.ble c hi
  | .word _ | .semi _ | .token _ _ => false

end Elem

mutual
/-- The code points of a tree of the lexical grammar, in front of `acc`. -/
def Raw.cps : Raw → List Nat → List Nat
  | .absent, acc => acc
  | .leaf _ _ c, acc => c :: acc
  | .node _ _ ks, acc => Raw.cpsAll ks acc
/-- The code points of a list of trees, in front of `acc`. -/
def Raw.cpsAll : List Raw → List Nat → List Nat
  | [], acc => acc
  | k :: ks, acc => k.cps (Raw.cpsAll ks acc)
end

/-- Is the text `cs` one that `es` describes? -/
def describes (U : Unicode) : List Elem → List Nat → Bool
  | [], [] => true
  | e :: es, c :: cs => e.holds U c && describes U es cs
  | _, _ => false

/-- The numeric value of a sequence of digits: the MV of |HexDigits| and |Hex4Digits| (§12.9.3.2). -/
def hexValue (cs : List Nat) : Nat := cs.foldl (fun n c => n * 16 + digit c) 0
where
  digit (c : Nat) : Nat :=
    if Nat.ble c 0x39 then c - 0x30 else if Nat.ble c 0x46 then c - 0x37 else c - 0x57

/-- A condition about the last symbol, whose code points are `cs`. -/
def onlyIfHolds (cs : List Nat) : OnlyIf → Bool
  | .valueAtMost _ n => Nat.ble (hexValue cs) n
  | .valueAbove _ n => !Nat.ble (hexValue cs) n
  | .valueIn _ lo hi => Nat.ble lo (hexValue cs) && Nat.ble (hexValue cs) hi
  | .valueNotIn _ lo hi => !(Nat.ble lo (hexValue cs) && Nat.ble (hexValue cs) hi)
  | .groupExists _ => false  -- `readSymbol` refuses it

/-- Does the source go on with this sequence? -/
def comesNext (U : Unicode) : List Ahead → List Ch → Bool
  | [], _ => true
  | .elem e :: es, c :: cs => e.holds U c.cp && comesNext U es cs
  | _, _ => false

/-- Does a restriction hold where the source goes on with `rest`, after the children `ks` (latest
first)? -/
def lexHolds (U : Unicode) (rest : List Ch) : Check → List Raw → Bool
  | .lookahead must seqs, _ => (seqs.any fun s => comesNext U s rest) == must
  | .butNot texts, k :: _ => !(texts.any fun t => describes U t (k.cps []))
  | .onlyIf c, k :: _ => onlyIfHolds (k.cps []) c
  | _, _ => false

/-- How the lexical grammar reads source text that starts with `cs`: boundary `j` is before the code
point `j`. -/
def lexReading (U : Unicode) (cs : List Ch) : Reading where
  elem j e r := ∃ c, cs[j]? = some c ∧ e.holds U c.cp = true ∧ r = .leaf c.start c.stop c.cp
  holds j c ks := lexHolds U (cs.drop j) c ks = true

end EcmaParse
