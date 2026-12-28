import Crypto.Number.Primes

/-!
# Certificates of primality

Certificates that hold and certificates that the kernel refuses. Those of the curves are in `Crypto.Number.Primes`.
-/

namespace Crypto.Test.Primes

open Crypto

/-- spec 063 FR5: a certificate holds for 13 with 2² and the number 2, and with 3 alone, which is more than the square root of 13
less 1. It does not hold for a number that is not prime: neither for 561, the first Carmichael number, which has a^560 = 1 for every
`a` that it shares no divisor with, but a^280 = 1 too, nor for 15. Nor does it with a factor that is not known to be prime, with
2 alone, which is too small a part of 12, with 3 as the number for 2², since 3⁶ = 1 modulo 13, or for 1. -/
theorem pocklington_refuses :
    Certificate.check [2] ⟨13, [⟨2, 2, 2⟩]⟩ ∧ Certificate.check [3] ⟨13, [⟨3, 1, 2⟩]⟩ ∧
      !(Certificate.check [2, 5, 7] ⟨561, [⟨2, 4, 2⟩, ⟨5, 1, 2⟩, ⟨7, 1, 2⟩]⟩) ∧ !(Certificate.check [2, 7] ⟨15, [⟨7, 1, 4⟩]⟩) ∧
      !(Certificate.check [] ⟨13, [⟨2, 2, 2⟩]⟩) ∧ !(Certificate.check [2] ⟨13, [⟨2, 1, 2⟩]⟩) ∧
      !(Certificate.check [2] ⟨13, [⟨2, 2, 3⟩]⟩) ∧ !(Certificate.check [] ⟨1, []⟩) := by decide

end Crypto.Test.Primes
