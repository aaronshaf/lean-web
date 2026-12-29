/-!
# Fields and codes that the texts print

What the standards show in tables and drawings is generated from them (`Compression/Gen/`), in these terms.
-/

namespace Compression

/-- Some bits of a number. "In the diagrams below, we number the bits of a byte so that bit 0 is the least-significant bit, i.e.,
the bits are numbered" (RFC 1950 §2.1, RFC 1951 §3.1, RFC 1952 §2.1), and so do RFC 7932 (§1.5) and RFC 8878: "In Table 3, bit 7
is the highest bit, while bit 0 is the lowest one" (§3.1.1.1.1). -/
structure Field where
  /-- The number of its lowest bit. -/
  low : Nat
  /-- How many bits it has. -/
  count : Nat
deriving Repr, DecidableEq, Inhabited

/-- The value of a field: `FDICT.of flg`. -/
def Field.of (f : Field) (value : Nat) : Nat := (value >>> f.low) % (1 <<< f.count)

/-- A number of things that a field says: they are at least `least`, so the field has only what is above it, and at most
`most`. -/
structure Count where
  field : Field
  least : Nat
  most : Nat
deriving Repr, DecidableEq

/-- The number of things: `HLIT.of header`. -/
def Count.of (c : Count) (value : Nat) : Nat := c.field.of value + c.least

/-- How the Literals_Section_Header of a block is, for a value of Size_Format (RFC 8878 §3.1.1.3.1.1). -/
structure SizeFormat where
  /-- How many streams follow. -/
  streams : Nat
  /-- How many bytes the header has. -/
  bytes : Nat
  /-- The smallest Regenerated_Size. -/
  least : Nat
  /-- Regenerated_Size. -/
  regenerated : Field
  /-- Compressed_Size, without any bits when it is not there. -/
  compressed : Field
deriving Repr, DecidableEq, Inhabited

end Compression
