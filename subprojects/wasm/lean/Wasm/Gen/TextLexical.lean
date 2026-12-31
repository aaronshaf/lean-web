import Wasm.Gen.BinaryModules

/-!
Generated from `specification/wasm-latest/6.0-text.lexical.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `Tchar` -/
inductive Spec.Tchar : List Char → Char → Prop where
  | mk {v : Char} :
      v.toNat ≤ 0xD7FF →
      Spec.Tchar [v] v
  | mk_2 {v : Char} :
      0xE000 ≤ v.toNat →
      Spec.Tchar [v] v

/-- `Tsource` -/
inductive Spec.Tsource : List Char → Prop where
  | mk {bss : List (List Char)} {chars : List Char} :
      bss.length = chars.length →
      (∀ bs char, (bs, char) ∈ List.zip bss chars → Spec.Tchar bs char) →
      Spec.Tsource bss.flatten

/-- `TuNplain` -/
inductive Spec.TuNplain : List Char → Prop where
  | mk :
      Spec.TuNplain []

/-- `TsNplain` -/
inductive Spec.TsNplain : List Char → Prop where
  | mk :
      Spec.TsNplain []

/-- `TfNplain` -/
inductive Spec.TfNplain : List Char → Prop where
  | mk :
      Spec.TfNplain []

mutual
/-- `Tblockcomment` -/
inductive Spec.Tblockcomment : List Char → Prop where
  | mk {bss : List (List Char)} {k : Nat} :
      (∀ bs ∈ bss, Spec.Tblockchar bs) →
      Spec.Tblockcomment ("(;".toList ++ bss.flatten ++ (List.replicate k ";".toList).flatten ++ ";)".toList)

/-- `Tblockchar` -/
inductive Spec.Tblockchar : List Char → Prop where
  | char {c : Char} {bs : List Char} :
      Spec.Tchar bs c →
      c ≠ Char.ofNat 0x3B →
      c ≠ Char.ofNat 0x28 →
      Spec.Tblockchar bs
  | char_2 {c : Char} {k : Nat} {bs : List Char} :
      k ≠ 0 →
      Spec.Tchar bs c →
      c ≠ Char.ofNat 0x3B →
      c ≠ Char.ofNat 0x29 →
      c ≠ Char.ofNat 0x28 →
      Spec.Tblockchar ((List.replicate k ";".toList).flatten ++ bs)
  | char_3 {c : Char} {k k_1 : Nat} {bs : List Char} :
      k_1 ≠ 0 →
      Spec.Tchar bs c →
      c ≠ Char.ofNat 0x3B →
      c ≠ Char.ofNat 0x28 →
      Spec.Tblockchar ((List.replicate k ";".toList).flatten ++ (List.replicate k_1 "(".toList).flatten ++ bs)
  | blockcomment {k k_1 : Nat} {bs : List Char} :
      Spec.Tblockcomment bs →
      Spec.Tblockchar ((List.replicate k ";".toList).flatten ++ (List.replicate k_1 "(".toList).flatten ++ bs)
end

/-- `Teof` -/
inductive Spec.Teof : List Char → Prop where
  | mk :
      Spec.Teof []

/-- `Tlinechar` -/
inductive Spec.Tlinechar : List Char → Prop where
  | mk {c : Char} {bs : List Char} :
      Spec.Tchar bs c →
      c.toNat ≠ 10 →
      c.toNat ≠ 13 →
      Spec.Tlinechar bs

/-- `Tnewline` -/
inductive Spec.Tnewline : List Char → Prop where
  | mk :
      Spec.Tnewline [Char.ofNat 0x0A]
  | mk_2 :
      Spec.Tnewline [Char.ofNat 0x0D]
  | mk_3 :
      Spec.Tnewline [Char.ofNat 0x0D, Char.ofNat 0x0A]

mutual
/-- `Tlinecomment` -/
inductive Spec.Tlinecomment : List Char → Prop where
  | mk {bss : List (List Char)} {bs_1 : List Char} :
      (∀ bs ∈ bss, Spec.Tlinechar bs) →
      Spec.Tlinecomment.or1 bs_1 →
      Spec.Tlinecomment (";;".toList ++ bss.flatten ++ bs_1)

/-- Alternatives in `Spec.Tlinecomment` -/
inductive Spec.Tlinecomment.or1 : List Char → Prop where
  | case_1 {bs : List Char} :
      Spec.Tnewline bs →
      Spec.Tlinecomment.or1 bs
  | case_2 {bs : List Char} :
      Spec.Teof bs →
      Spec.Tlinecomment.or1 bs
end

/-- `Tcomment` -/
inductive Spec.Tcomment : List Char → Prop where
  | linecomment {bs : List Char} :
      Spec.Tlinecomment bs →
      Spec.Tcomment bs
  | blockcomment {bs : List Char} :
      Spec.Tblockcomment bs →
      Spec.Tcomment bs

/-- `Tformat` -/
inductive Spec.Tformat : List Char → Prop where
  | newline {bs : List Char} :
      Spec.Tnewline bs →
      Spec.Tformat bs
  | mk :
      Spec.Tformat [Char.ofNat 0x09]

end Wasm
