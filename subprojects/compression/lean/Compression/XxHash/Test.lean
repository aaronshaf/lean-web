import Compression.XxHash.Digest

/-!
# Tests of the xxHash digests

The digests are those of two programs that have the reference implementation's or their own code: Node exports XXH32 and XXH64 of the
reference implementation (`ZSTD_XXH32`, `ZSTD_XXH64`), and LLVM's linker names a file by XXH3-64 (`--build-id=fast`): it takes the digest of
each megabyte, and then that of these digests one after the other.
-/

namespace Compression.XxHash.Test

open XxHash Gen.XxHash

/-- Bytes that look like any: the fifth ones of the numbers of a shift register. -/
def bytes (count : Nat) : ByteArray := Id.run do
  let mut x : UInt64 := 88172645463325252
  let mut out := ByteArray.empty
  for _ in [0:count] do
    x := x ^^^ x <<< 13
    x := x ^^^ x >>> 7
    x := x ^^^ x <<< 17
    out := out.push (x >>> 32).toUInt8
  return out

/-- spec 062 FR18: XXH32 and XXH64 for inputs around the sizes of a lane and of a stripe, with several seeds. Each row has how many bytes there
are, from the place on that is what is left of that number by 7, the number of the seed, and both digests of Node 26.15.1. -/
def digests_of_node : Bool :=
  let all := bytes 1206
  let seeds : Array UInt64 := #[0, 1, 0x9E3779B185EBCA8D, 0xFFFFFFFFFFFFFFFF]
  let rows : List (Nat × Nat × UInt32 × UInt64) := [
      (0, 0, 0x02cc5d05, 0xef46db3751d8e999), (0, 1, 0x0b2cb792, 0xd5afba1336a3be4b),
      (0, 2, 0x058efd0e, 0x0b303d920ec349df), (0, 3, 0x9061da9d, 0x298f4c84b24f5380),
      (1, 0, 0x6d794da3, 0xbd747780ea0807ea), (3, 0, 0x83811ef6, 0xec19b724d243cda2),
      (4, 0, 0xe217e894, 0xe3e6597c466f50e4), (7, 0, 0xa55fa642, 0x0053b1e24875ff8a),
      (8, 0, 0xd7d79191, 0x86686ae54dad2f51), (15, 0, 0xe5b2daa5, 0xac236b0c83033923),
      (16, 0, 0xe3daa6a0, 0xe970df0c5a686ccb), (17, 0, 0xf1680d82, 0xc84bf8a32c046cd5),
      (17, 1, 0x6d334318, 0xaaa5e391d39b79f1), (17, 2, 0x412350e6, 0x11c30345344a4ab7),
      (17, 3, 0x4e3e7245, 0xca49b25413647eb3), (31, 0, 0xa0941926, 0x193a23f4bf1b4e8a),
      (32, 0, 0xa431143f, 0x8e436069b2b0c90a), (33, 0, 0xb9f125de, 0x96c91eff7e005f97),
      (33, 1, 0x7062cfa1, 0x3e2de5c613e11edd), (33, 2, 0xa0b8ccd9, 0x26f1cb73a768c458),
      (33, 3, 0xfa408d85, 0x09e9ee61a9f2485f), (63, 0, 0x33ae95e1, 0x6f3c0375a70af811),
      (64, 0, 0x7abd55ee, 0xdd4ebbb1bd5b652e), (100, 0, 0xfedd5edf, 0xf1d6cc31de121d57),
      (1199, 0, 0xb90528a3, 0xfc103ed0da283e68), (1199, 1, 0xe1f65f2c, 0x63b98ae643c988c8),
      (1199, 2, 0xf698e4b0, 0x7e9394fcd17d43c8), (1199, 3, 0x2aff7377, 0xb8b4e3ccde1ba348)]
  rows.all fun (n, s, short, long) =>
    let data := all.extract (n % 7) (n % 7 + n)
    digest32 data seeds[s]!.toUInt32 == short && digest64 data seeds[s]! == long

#guard digests_of_node

/-- spec 062 FR18: XXH3-64 as LLD 23.1.8 has it, of the digests of the parts of six files: for 8, 16, 40, 128, 136 and 248 bytes, which are of
all kinds but those of 1 to 3 bytes and of none. -/
def digests_of_llvm : Bool :=
  let again (count : Nat) : ByteArray := (List.replicate count (hex "b8d24e8b99825a43")).foldl (· ++ ·) .empty
  let rows : List (ByteArray × UInt64) := [
    (hex "7ea221b2e02072d7", 0x4c375d427cd40078),
    (hex "f566408e3831c89a a415f3e61a439bc2", 0xce00ff743bb42546),
    (hex "b46a280b4a15475e" ++ again 3 ++ hex "fc62eb26dc03d1a3", 0x90ed66651c2c21fb),
    (hex "0b50641fc6458eea" ++ again 14 ++ hex "98c73657d158a1bb", 0xc9edabcdd2f02a4f),
    (hex "45ee86be46af0a1a" ++ again 15 ++ hex "6879b6c1ae6daf2b", 0x8e2b54e3ca76f627),
    (hex "65812a6bd425ea4f" ++ again 29 ++ hex "0c331782331f4861", 0x61db1476c672c35e)]
  rows.all fun (data, digest) => digest3 data == digest

#guard digests_of_llvm

/-- spec 062 FR18: what the text says of the digests of all sizes. XXH3-64 is the lower half of XXH3-128 for 1 to 3 bytes and for more than
240, and for others it need not be. With the default secret given as one, a digest is that without a seed. A seed of 0 changes no secret. And
a seed changes every digest. -/
def halves_of_xxh3 : Bool :=
  let all := bytes 2100
  let sizes := [0, 1, 2, 3, 4, 8, 9, 16, 17, 32, 33, 64, 65, 128, 129, 144, 239, 240, 241, 1024, 1025, 1088, 2048, 2049, 2100]
  let own := Key.secret Xxh3.defaultSecret (by decide +kernel)
  sizes.all fun n =>
    let data := all.extract 0 n
    (digest3 data == (digest128 data).1) == (1 ≤ n ∧ n ≤ 3 ∨ 240 < n) &&
      digest3 data == digest3 data own && digest128 data == digest128 data own && digest3 data != digest3 data (.seed 1) &&
      digest128 data != digest128 data (.seed 1)

#guard halves_of_xxh3

/-- spec 062 FR18: the bytes of a digest, the most significant first. -/
theorem digests_as_bytes : canonical 8 0x0123456789ABCDEF = [0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF] := by decide +kernel

/-- spec 062 FR18, spec 005 FR15: a word turned around by its bytes, and by its bits. -/
theorem words_turned_around :
    bswap32 0x01020304 = 0x04030201 ∧ bswap64 0x0102030405060708 = 0x0807060504030201 ∧ rotate32 0x80000001 1 = 3 ∧
    rotate64 0x8000000000000001 1 = 3 ∧ lowerHalf (full 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF) = 1 ∧
    higherHalf (full 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF) = 0xFFFFFFFFFFFFFFFE := by
  decide +kernel

end Compression.XxHash.Test
