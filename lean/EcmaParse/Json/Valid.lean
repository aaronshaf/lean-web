import Ecma.Machine.Eval
import EcmaParse.Syntax.Ops

/-!
# What `JSON.parse` asks the parser

“… is not a valid JSON text as specified in ECMA-404” (§25.5.2.1): `isMatchedBy_spec` says that the machine's answer is that of the
productions, for the code points of the String.
-/

namespace EcmaParse
open Ecma Ecma.Machine Ecma.Notation

/-- The parser and the machine know surrogates by the same intervals. -/
theorem surrogates (u v : Nat) : (Nat.beq (Nat.div u 1024) 54 && Nat.beq (Nat.div v 1024) 55) = (isLeading u && isTrailing v) := by
  have hu : Nat.div u 1024 = u / 1024 := rfl
  have hv : Nat.div v 1024 = v / 1024 := rfl
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, isLeading, isTrailing, Nat.beq_eq, Nat.ble_eq, hu, hv]
  omega

/-- The parser and the machine read UTF-16 alike. -/
theorem decode_cps (us : List Nat) (pos : Nat) : (decode pos us).map Ch.cp = Prim.codePointsOf us := by
  induction pos, us using decode.induct with
  | case1 pos => rfl
  | case2 pos u => rfl
  | case3 pos u v us h ih =>
    simp only [decode, h, ite_true, Prim.codePointsOf, surrogates, List.map_cons, ih]
  | case4 pos u v us h ih =>
    simp only [decode, h, Bool.false_eq_true, ite_false, Prim.codePointsOf, surrogates, List.map_cons, ih]

namespace Json
variable {M : Model}

/-- The code points `cps`, each with its place in the text. -/
def places (cps : List Nat) : List Ch := decode 0 (Prim.encode cps)

/-- spec 015 FR9 (§25.5.2.1): when the machine answers whether some code points are a JSON text, they are one exactly if the
productions of ECMA-404 derive them from |JSONText|. -/
theorem isMatchedBy_spec {E : Env M} {edition : Edition} (hE : E.prog.parser = edition.ops) {cps : List Nat} {b : Bool}
    (h : isMatchedBy E cps n%"JSONText" = .ok b) :
    (places cps).map Ch.cp = cps ∧
    (b = true ↔ ∃ t, Derives productions .codePoints (lexReading unicode (places cps)) n%"JSONText" 0 0 cps.length t) := by
  unfold isMatchedBy at h
  split at h
  · rename_i same
    have hcps : (places cps).map Ch.cp = cps := (decode_cps _ 0).trans (eq_of_beq same)
    have hlen : (places cps).length = cps.length := by
      have := congrArg List.length hcps
      rwa [List.length_map] at this
    refine ⟨hcps, ?_⟩
    rw [hE] at h
    have hp : edition.ops.parse n%"JSONText" 0 false (Prim.encode cps) =
        match lexer.whole n%"JSONText" 0 (places cps) with
        | some answer => Edition.textNode false answer
        | none => edition.source.parse edition.roles n%"JSONText" 0 false (places cps) := rfl
    have known : ∃ answer, lexer.whole n%"JSONText" 0 (places cps) = some answer := by
      unfold Lexer.whole
      split
      · rename_i none
        exact absurd none (by decide +kernel)
      · exact ⟨_, rfl⟩
    obtain ⟨answer, ha⟩ := known
    rw [hp, ha] at h
    cases answer with
    | ok r =>
      have valid := valid_iff ha
      rw [hlen] at valid
      cases r with
      | some t => cases h; exact ⟨fun _ => ⟨t, (valid t).1 rfl⟩, fun _ => rfl⟩
      | none => cases h; exact ⟨(nomatch ·), fun ⟨t, ht⟩ => nomatch (valid t).2 ht⟩
    | ambiguous => cases h
    | limit => cases h
  · cases h

end Json
end EcmaParse
