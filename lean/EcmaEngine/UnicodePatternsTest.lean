import EcmaEngine.UnicodeRules1Test
import EcmaEngine.UnicodeRules2Test

/-!
# Annex B leaves Unicode patterns alone

"This alternative pattern grammar and semantics only changes the syntax and semantics of BMP patterns. The following grammar extensions include productions parameterized with
the [UnicodeMode] parameter. However, none of these extensions change the syntax of Unicode patterns recognized when parsing with the [UnicodeMode] parameter present on the goal
symbol" (§B.1.2). What a pattern with the flag `u` or `v` is made of are the nonterminals that |Pattern| reaches with [+UnicodeMode], each with the parameters that are set for it.
The kernel follows them through both grammars and compares their alternatives, and then what the rules say of each of these alternatives.
-/

namespace EcmaEngine.UnicodePatternsTest

open Ecma Ecma.Notation

/-- spec 010 FR12 (§B.1.2): "none of these extensions change the syntax of Unicode patterns recognized when parsing with the [UnicodeMode] parameter present on the goal symbol". The
annex gives [NamedCaptureGroups] to |CharacterEscape| and |IdentityEscape| too, where only alternatives without [UnicodeMode] ask for it, and |Term| has its alternatives in another order.
One more alternative of |ClassAtomNoDash| would be there by a slip of the text (docs/spec-issues/backslash-c-in-a-class.md). -/
theorem grammar_is_the_same : isSameGrammar main annex starts = true := by decide +kernel

/-- spec 010 FR12, spec 005 FR13: a grammar is another one with an alternative more or less, an alternative without its guard, or one with another terminal, another argument, no lookahead or no
exception. -/
theorem other_grammars_are_others :
    let with_ (x : Name) (f : List Alternative → List Alternative) : Goal × Notation.Program :=
      (goal annex x [n%"UnicodeMode"], { annex with productions := annex.productions.modify (fun p => { p with alternatives := f p.alternatives }) x })
    let symbols (f : List Symbol → List Symbol) (as : List Alternative) := as.map fun a => { a with symbols := f a.symbols }
    let changed := [with_ n%"ClassEscape" (·.drop 1), with_ n%"ClassEscape" (fun as => as ++ [{ id := 0, guards := [], symbols := [.terminal [0x5D]] }]),
      with_ n%"CharacterClassEscape" (·.map fun a => { a with guards := a.guards.map fun (isSet, x) => (!isSet, x) }), with_ n%"IdentityEscape" (·.map fun a => { a with guards := [] }),
      with_ n%"ControlEscape" (symbols fun _ => [.terminal [0x66]]), with_ n%"GroupName" (symbols (·.map fun | .nonterminal x _ => .nonterminal x [⟨n%"UnicodeMode", .unset⟩] | s => s)),
      with_ n%"DecimalEscape" (symbols (·.take 2)), with_ n%"PatternCharacter" (symbols fun _ => [.nonterminal n%"SourceCharacter" []])]
    changed.all (fun (g, B) => isSameGrammar main annex [g] && !isSameGrammar main B [g]) = true := by decide +kernel

theorem of_parts (n : Nat) (gs : List Goal) (h : ∀ i, i < n → hasSameRules main annex ((gs.drop (16 * i)).take 16) = true) :
    hasSameRules main annex (gs.take (16 * n)) = true := by
  induction n with
  | zero => simp [hasSameRules]
  | succ n ih =>
    have h₁ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h₂ := h n (Nat.lt_succ_self n)
    unfold hasSameRules at *
    rw [Nat.mul_succ, List.take_add, List.all_append, h₁, h₂]
    rfl

/-- spec 010 FR12 (§B.1.2): "This alternative pattern grammar and semantics only changes the syntax and semantics of BMP patterns": each of the alternatives of a Unicode pattern has the
same early errors and the same rules of every syntax-directed operation as in the main text, and there are no other operations, nor another default of one. `expr`, `cond` and `rule` say where
the words of the annex differ and mean the same. -/
theorem rules_are_the_same : hasSameRules main annex ((goals annex).getD []) = true ∧ (goals annex).isSome = true ∧ main.sdos.toList.map (·.1) = annex.sdos.toList.map (·.1) ∧
    (annex.sdos.toList.zip main.sdos.toList).all (fun ((_, a), (_, b)) => hasSameHeader a b) = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hn : (((goals annex).getD []).length ≤ 16 * 8) := by decide +kernel
  have h := of_parts 8 ((goals annex).getD []) fun i hi => by
    match i, hi with
    | 0, _ => exact part0
    | 1, _ => exact part1
    | 2, _ => exact part2
    | 3, _ => exact part3
    | 4, _ => exact part4
    | 5, _ => exact part5
    | 6, _ => exact part6
    | 7, _ => exact part7
  rwa [List.take_of_length_le hn] at h

/-- spec 010 FR12 (§B.1.2): `expr` and `cond` pass over |ExtendedAtom|, for no Unicode pattern has one. -/
theorem no_extended_atoms : ((goals annex).map fun gs => gs.any fun g => Nat.beq g.1 n%"ExtendedAtom") = some false := by decide +kernel

/-- spec 010 FR12 (§B.1.2.8.1): `expr` takes CharacterRangeOrUnion(_rer_, _A_, _B_) for CharacterRange(_A_, _B_): it begins with "If HasEitherUnicodeFlag(_rer_) is *false*", which is not so for the RegExp Record of a
Unicode pattern (§22.2.3.3), and all that comes behind that is "Return CharacterRange(_A_, _B_)". -/
theorem ranges_of_unicode_patterns : (match (annex.algs.find? n%"CharacterRangeOrUnion").map (fun a => (a.params.map (·.name), a.body)) with
    | some ([rer, a, b], .steps [.if_ _ (.is (.call f [.var rer']) (.lit (.bool false))) _ [], .return_ _ (.call g [.var a', .var b'])]) =>
      Nat.beq f n%"HasEitherUnicodeFlag" && Nat.beq g n%"CharacterRange" && Nat.beq rer rer' && Nat.beq a a' && Nat.beq b b'
    | _ => false) = true := by decide +kernel

/-- The steps of ParsePattern without those of its last "Else", which are for a pattern with neither `u` nor `v`. -/
def withAFlag : List Notation.Step → List Notation.Step
  | [.if_ p c ss [.if_ q (.is (.var v) (.lit (.bool true))) ts [.if_ r (.is (.var u) (.lit (.bool true))) us _]], s] =>
    [.if_ p c ss [.if_ q (.is (.var v) (.lit (.bool true))) ts [.if_ r (.is (.var u) (.lit (.bool true))) us []]], s]
  | _ => []

/-- Whether an operation, function or method of the main text has the same steps with the annex; ParsePattern has them for a pattern with a flag. -/
def isSameWithAnnex (a : Alg) : Bool := match annex.algs.find? a.id with
  | some b => alg b a || Nat.beq a.id n%"ParsePattern" && params b.params a.params && match b.body, a.body with
    | .steps ss, .steps ts => !(withAFlag ss).isEmpty && steps (withAFlag ss) (withAFlag ts)
    | _, _ => false
  | none => false

/-- spec 010 FR12 (§B.1.2, §B.1.2.9): every operation, function and method of the main text has the same steps with the annex, but for ParsePattern, and that one does so for a pattern with a
flag. -/
theorem algorithms_are_the_same : Everywhere.all isSameWithAnnex main.algs = true := by
  refine Everywhere.of_parts isSameWithAnnex 3 _ (by decide +kernel) ?_
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change Everywhere.all _ _ = true; decide +kernel

/-- spec 010 FR12, spec 005 FR13: with another rule for an alternative, one more or none, or another early error, the rules are not the same, and an algorithm with other steps is another. -/
theorem other_rules_are_others :
    let with_ (op alt : Name) (f : List SdoCase → List SdoCase) : Notation.Program :=
      { annex with sdos := annex.sdos.modify (fun sdo => { sdo with rules := sdo.rules.modify f alt }) op }
    let some_ : List Goal := [(n%"Atom", [n%"UnicodeMode", n%"NamedCaptureGroups"]), (n%"ClassAtom", [n%"UnicodeMode", n%"NamedCaptureGroups"]),
      (n%"NonemptyClassRanges", [n%"UnicodeMode", n%"NamedCaptureGroups"])]
    hasSameRules main annex some_ = true ∧
    [with_ n%"CompileAtom" n%"Atom.2" (·.map fun c => { c with alg := { c.alg with body := .steps [.return_ 1 (.var n%"rer")] } }),
      with_ n%"CompileAtom" n%"Atom.2" fun _ => [], with_ n%"IsCharacterClass" n%"ClassAtom.1" fun cs => cs ++ cs,
      { annex with earlyErrors := annex.earlyErrors.modify (fun _ => []) n%"NonemptyClassRanges.3" },
      { annex with earlyErrors := annex.earlyErrors.modify (·.map fun c => { c with rules := c.rules.drop 1 }) n%"NonemptyClassRanges.3" }].all (fun B => !hasSameRules main B some_) = true ∧
    ((main.algs.find? n%"CharacterRange").map fun a => isSameWithAnnex a && !isSameWithAnnex { a with body := .steps [] }) = some true ∧
    ((main.sdos.find? n%"Contains").map fun a => hasSameHeader a a && !hasSameHeader { a with otherwise := none } a && !hasSameHeader { a with params := [] } a) = some true := by
  decide +kernel

end EcmaEngine.UnicodePatternsTest
