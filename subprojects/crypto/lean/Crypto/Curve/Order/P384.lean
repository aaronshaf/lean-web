import Crypto.Curve.Order.Parts

/-!
# The order of the base point of P-384

The kernel computes the multiple n·G by double-and-add, 64 bits in a theorem (`After`).
-/

namespace Crypto.Curves

set_option maxRecDepth 100000 in
private theorem P384.after320 : After P384 320 (pointAt P384
    0x127988c63c9328dd60dfd83b205a3ae1123e7f8f89e7d9e726c1f58ea69039a6e24efc663a13fde1af118ef7617501ff
    0xfa5a1db9013191fad4311e5ebe5c4d37cd63c1ee5337ecec8baa7efe5774e95701476776ac4a3fe80eac6612282529a9) :=
  .next (count := 64) (After.start P384) (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P384.after256 : After P384 256 (pointAt P384
    0x6488912f76b3b099a8d5244c34bd18b398ad613b216d2cadb2a2e89030c096cdb86128ab7f618af3c9fde3e2f6bd0c1e
    0x6a8e65ff892903790b6a28cae02e411976852bd4002a46746a6da69f56f2c039403ee4f5f9f09bfcc3efa172c19d36ce) :=
  .next (count := 64) P384.after320 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P384.after192 : After P384 192 (pointAt P384
    0x730e90447dac560aa1fce5d08d605c328c549f505153eaab712cc1a78a3e1486bda87653bd3c0dbb64868eae18242720
    0x956ab7f4d2096d9061fdc871806ce74914ea5b0b1d7c62955451f99b0e84dcc5a841ff398e0760fd35d70f188477d2bb) :=
  .next (count := 64) P384.after256 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P384.after128 : After P384 128 (pointAt P384
    0xedffedaa638c9f2f1624d6174d21cc7f1ab0a27109a538680d22a8038a4ddf4bb0db19c2bacc9fdca9fbf1bf31528b72
    0x90e979bb7b5672a75084d80ab8a76886cc7fd98f52b32254bb4b1b3e17866446f6d8b595a9d3a11bd5f50158b9dda2f1) :=
  .next (count := 64) P384.after192 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P384.after64 : After P384 64 (pointAt P384
    0xe5a7c8b99c1d2b900934e3328eaa52c7cb8387479dcf92b79bf28b3fc18106f58dfad4fbf0a5cd9a288c01ae13ca30eb
    0x6cee6b3a4f8856f8410b54a418bc8d8d4f38de1484746e4f400768dcd1501bbf54d3239b367ca9b764aee6fccf8b3ee9) :=
  .next (count := 64) P384.after128 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P384.after0 : After P384 0 .infinity :=
  .next (count := 64) P384.after64 (by decide +kernel)

/-- spec 063 FR5: the base point of P-384 has the order n that the curve says (SP 800-186, 3.2.1.4). -/
theorem P384.order : (Point.base P384).mul P384.n = .infinity := P384.after0.mul

end Crypto.Curves
