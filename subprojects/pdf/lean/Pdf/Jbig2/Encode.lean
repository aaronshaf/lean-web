import Pdf.Jbig2.Coder

/-!
# The encoder of the arithmetic coder (ITU-T T.88, E.2)

It writes the decisions that `Pdf.Jbig2.decision` reads, with the same contexts and the same estimates.
-/

namespace Pdf.Jbig2

namespace Encode

/-- The registers of the encoder (E.2.1), the byte that a carry can still change, and those before it. -/
structure Coder where
  c : UInt32 := 0
  a : UInt32 := 0x8000
  ct : Nat := 12
  /-- The byte at which it is. Before the first one is written, that is what stands in front of it. -/
  b : UInt8 := 0
  hasBegun : Bool := false
  output : ByteArray := .empty
  contexts : ByteArray
deriving Inhabited

/-- INITENC (E.2.8, Figure E.10), behind some byte. -/
def start (contexts : ByteArray) (before : UInt8 := 0) : Coder := { contexts, b := before, ct := if before = 0xFF then 13 else 12 }

/-- The next byte, behind which the one that was there can't change any more. -/
def Coder.next (coder : Coder) (b : UInt8) : Coder :=
  { coder with output := if coder.hasBegun then coder.output.push coder.b else coder.output, b, hasBegun := true }

/-- BYTEOUT (E.2.7, Figure E.9). Behind a byte of eight 1s the next one has only seven bits, so that a carry ends there. -/
def byteOut (coder : Coder) : Coder :=
  let short (coder : Coder) : Coder := { coder.next (coder.c >>> 20).toUInt8 with c := coder.c &&& 0xFFFFF, ct := 7 }
  let long (coder : Coder) : Coder := { coder.next (coder.c >>> 19).toUInt8 with c := coder.c &&& 0x7FFFF, ct := 8 }
  if coder.b = 0xFF then short coder
  else if coder.c < 0x8000000 then long coder
  else
    let coder := { coder with b := coder.b + 1 }
    if coder.b = 0xFF then short { coder with c := coder.c &&& 0x7FFFFFF } else long coder

/-- RENORME (E.2.6, Figure E.8). -/
def renormalize : (fuel : Nat) → Coder → Coder
  | 0, coder => coder
  | fuel + 1, coder =>
    let coder := { coder with a := coder.a <<< 1, c := coder.c <<< 1, ct := coder.ct - 1 }
    let coder := if coder.ct = 0 then byteOut coder else coder
    if coder.a &&& 0x8000 = 0 then renormalize fuel coder else coder

/-- ENCODE (E.2.2 to E.2.4, Figures E.3 to E.7): a decision, in a context by its number. Whichever of the two intervals is the smaller one
belongs to the less probable decision, and the lower one is the one that leaves the code as it is. -/
def decision (coder : Coder) (context : Nat) (isOne : Bool) : Coder :=
  let { c, a, ct, b, hasBegun, output, contexts } := coder
  if inside : context < contexts.size then
    let own := contexts[context]
    let { qe, more, less } := estimateOf own
    let a := a - qe
    let isMore : Bool := isOne = (own &&& 1 = 1)
    if isMore && a &&& 0x8000 ≠ 0 then { c := c + qe, a, ct, b, hasBegun, output, contexts }
    else
      let (c, a) := if isMore = (a < qe) then (c, qe) else (c + qe, a)
      renormalize 16 { c, a, ct, b, hasBegun, output, contexts := contexts.set context (if isMore then more else less) inside }
  else { c, a, ct, b, hasBegun, output, contexts }

/-- FLUSH (E.2.9, Figures E.11 and E.12): as many 1s as fit, and the marker that ends the data. Pairs of bytes in front of it that a decoder
would have made itself can go or stay (E.2.10), and stay here. -/
def finish (coder : Coder) : ByteArray :=
  let most := coder.c ||| 0xFFFF
  let c := if coder.c + coder.a ≤ most then most - 0x8000 else most
  let out (coder : Coder) : Coder := byteOut { coder with c := coder.c <<< UInt32.ofNat coder.ct }
  let coder := out (out { coder with c })
  let coder := if coder.b = 0xFF then coder else coder.next 0xFF
  (coder.output.push coder.b).push 0xAC

end Encode

end Pdf.Jbig2
