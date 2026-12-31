import Compression.Brotli.Stream
import Compression.Deflate.Messages
import Compression.Gzip
import Compression.Lzw.Expand
import Compression.Zlib
import Compression.Zstd.Frame

/-!
# The one interface of the decoders (spec 062 FR6)
-/

namespace Compression.InterfaceTest

/-- spec 062 FR6: every decoder is a function from bytes, limits, rules and what else its format takes to `Decoded`, and it is what its `Format` gives, whose
state somebody can keep between two pieces of input. -/
theorem every_decoder_has_the_one_interface (data : ByteArray) (limits : Limits) :
    (∀ rules history, Deflate.decode data limits rules history = (Deflate.format rules history).decode data limits) ∧
    (∀ rules dictionaries, Zlib.decode data limits rules dictionaries = (Zlib.format rules dictionaries).decode data limits) ∧
    (∀ rules, Gzip.decode data limits rules = (Gzip.format rules).decode data limits) ∧
    (∀ rules, Gzip.decodeFile data limits rules = (Gzip.files rules).decodeAll (·.member matches .header) data limits) ∧
    (∀ rules shared, Brotli.decode data limits rules shared = (Brotli.format rules shared).decode data limits) ∧
    (∀ rules dictionary, Zstd.decode data limits rules dictionary = (Zstd.format rules dictionary).decode data limits) ∧
    (∀ rules dictionary, Zstd.decodeFrames data limits rules dictionary =
      (Zstd.frames rules dictionary).decodeAll (· matches .start) data limits) ∧
    -- An image says its minimum code size before its codes, and some are none.
    (∀ size (rules : Lzw.Rules) memory, rules.takes size →
      Lzw.decode size data limits rules memory = (Lzw.format rules size memory).decode data limits) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ h => ?_⟩
  unfold Lzw.decode Lzw.expand
  rw [ite_eq_left h]
  rfl

end Compression.InterfaceTest
