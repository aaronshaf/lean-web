import Crypto.Cipher.Aes

/-!
# The rounds of AES

All that FIPS 197, Appendix B shows of the cipher with a key of 128 bits: the state at the start of each round, after each of its steps, and the round key. The numbers are the text's.
-/

namespace Crypto.Test.Examples.Aes

open Crypto

/-- The sixteen bytes of a state, row by row. -/
def rows (s : Aes.State) : List UInt8 :=
  let columns := [s.v0, s.v1, s.v2, s.v3]
  columns.map (·.a0) ++ columns.map (·.a1) ++ columns.map (·.a2) ++ columns.map (·.a3)

/-- States beside each other, as the lines of the page have them: the first row of each, then the second. -/
def beside (states : List Aes.State) : List UInt8 :=
  (List.range 4).flatMap fun (row : Nat) => states.flatMap fun s => ((rows s).drop (4 * row)).take 4

/-- What the page shows of the rounds: the state at the start, after SUBBYTES(), SHIFTROWS() and MIXCOLUMNS(), and the round key. The last round mixes no columns, and the output is
the last. -/
def shown : List Aes.State → Aes.State → List UInt8
  | [], s => rows s
  | key :: keys, s =>
    let (bytes, shifted) := (s.subBytes, s.subBytes.shiftRows)
    if keys.isEmpty then beside [s, bytes, shifted, key] ++ shown keys (shifted.addRoundKey key)
    else beside [s, bytes, shifted, shifted.mixColumns, key] ++ shown keys (shifted.mixColumns.addRoundKey key)

/-- spec 063 FR2: all of the example (see FIPS 197, Appendix B). -/
def rounds : Bool :=
  let input := Aes.State.ofBlock (Block.read (ofNatBE 16 0x3243f6a8885a308d313198a2e0370734) 0)
  let key := ofNatBE 16 0x2b7e151628aed2a6abf7158809cf4f3c
  match Aes.expandKey key 10 with
  | first :: keys =>
    let all : ByteArray := ⟨(beside [input, first] ++ shown keys (input.addRoundKey first)).toArray⟩
    let output := Block.read (ofNatBE 16 0x3925841d02dc09fbdc118597196a0b32) 0
    (Aes.withKey key).any (fun c => c.encrypt input.toBlock == output) && all == ofNatBE 832
      0x328831e02b28ab09435a31377eaef7cff630980715d2154fa88da23416a6883c19a09ae9d4e0b81ed4e0b81e04e04828a088232a3df4c6f827bfb441bfb4412766cbf806fa54a36ce3e28d4811985d525d5211988119d326fe2c3976be2b2a08aef1e53030aef1e5e59a7a4c17b13905a4686b0249457f7749457f77581bdb1bf27a59739c9f5b6adedb3902db3902de4d4be76bc29635597f35ea50d29687538753d296ca5acab095b980f6f22b434989f11a3b3b89f11af1aca8e5f2437a7faa618268acef1345acef1345752053bb3d471e6d8fddd23273c1b523c1b52373ec0bc0258016237a5fe34a46cf11d65ad65acf110963cfd047fe7e8803efd29a7bdfb5b8b87bdfb593337cdc7d3e443b48674dd65285e3f65285e3f60f606f5eefa8b6db6c1de35f50a411cfa411cf50d631c0b34452710b4e9db1582f5ec86ac86a2f5eda381013a55b25adee0d38e728d707949428d707a9bf6b01417f3b00e0c8d985e1e83597e1e8359725bdb64cd47cca119263b1b84ffbc86cfbc86c4fd1113a4cd183f2f97f6335bed2fb96ae96aed2fba9d133c0c69db815e8c050019bba537c7c9bba53ad688eb0f887bcbcf1c17c5da178104ca178104c4b2c33376d11dbca0092c8b5634fe8d54fe8d563864a9dd2880bf9006f4c8bd5a8293d033d03a8298d89f418a33e869355ef320cfcdf23fefefcdf236d80e8d87afd41fd263de8fdf7279b54f7279b54144627344e5f844e0e4164d2ab8343b58343b5ab1516462a545fa6a62eb7728b31a9403d403d31a9b51556d8f7c94fdc177da925f0ffd33f3ff0ffd3bfecd7430ef3b24f5a19a37abed40adabed40ada00b154faeab5317f4149e08c833be1643be1648351c8761bd28d2b8d42dc19042c86d4f2d4f22c862f896d9973baf529b11f650cc8c04dfefec8c04dd1ffcdea21d2602fea04658587f24d9787f24d974740a34cac19285783455d96ec6e4c906e4c90ec37d4709f77fad15c5c3398b04ac346e746e74ac394e43a4266dc2900f02dadc58cd895a6a68cd895eda5a6bcf321416eeb598b1be9cb3dafe9cb3dafd0c9e1b6402ea1c30931322e31322e0914ee3f63f238134289077d2c7d2c8907f9250c0c1e84e7d2725f94b5b5725f94a889c8a63902dc1925dc116a8409850b1dfb9732
  | [] => false
#guard rounds

end Crypto.Test.Examples.Aes
