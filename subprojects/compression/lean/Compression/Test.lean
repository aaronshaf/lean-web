import Compression.Deflate.Inflate

/-!
# Tests of what the formats share
-/

namespace Compression.Test

/-- 20,000 zero bytes, in 36. -/
def zeros : ByteArray := ⟨#[0xED, 0xC1, 0x31, 0x01, 0x00, 0x00, 0x00, 0xC2, 0xA0, 0xF5, 0x4F, 0x6D, 0x0D, 0x0F, 0xA0, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x78, 0x30]⟩

/-- spec 062 FR2: a stream that would give much more than its size stops at a limit by its name, with exactly the output that the
limit allows; and without a limit it gives all of it. -/
def decompression_bombs_stop_at_a_limit : Bool :=
  let all := Deflate.decode zeros
  let few := Deflate.decode zeros { output := some 1000 }
  let ratio := Deflate.decode zeros { ratio := some 100 }
  let exact := Deflate.decode zeros { output := some 20000 }
  all.ended == .done && all.output.size == 20000 && exact == all &&
  few.ended == .limit .output && few.output.size == 1000 && few.output == all.output.extract 0 1000 &&
  ratio.ended == .limit .ratio && ratio.output.size == 100 * ratio.used && ratio.used < 36

#guard decompression_bombs_stop_at_a_limit

end Compression.Test
