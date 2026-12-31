import Net.Wire.Codec

/-!
# Values that mean nothing

RFC 8701 keeps some values of each registry of TLS for nobody. Clients offer them, so that no server forgets to skip what it does
not know. `Net.Tls13.Offer.greased` puts them into a ClientHello.
-/

namespace Net.Tls

/-- One of the values that mean nothing (RFC 8701, 2): 0x0a0a, 0x1a1a, and so on up to 0xfafa. -/
def isGrease (value : Nat) : Bool :=
  value % 16 = 10 && value / 256 = value % 256

/-- The one of these that a random byte picks. -/
def grease (byte : UInt8) : Nat :=
  257 * (byte.toNat / 16 * 16 + 10)

/-- spec 069 FR10: each byte picks one of them. -/
theorem isGrease_grease (byte : UInt8) : isGrease (grease byte) = true := by
  have all : ∀ n < 16, isGrease (257 * (n * 16 + 10)) = true := by decide
  exact all _ (Nat.div_lt_of_lt_mul byte.toNat_lt)

end Net.Tls
