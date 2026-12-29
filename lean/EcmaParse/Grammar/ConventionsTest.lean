import Ecma.Gen.Es2026.Productions
import Ecma.Lower.Table
import Ecma.Utf16
import EcmaParse.Lex.Chars
import EcmaParse.Lex.Lexer
import EcmaParse.Meta.CompileGrammar

/-!
# The notation of grammars means what the standard says of it (§5.1.5)

`Derives` says what a production derives, with the abbreviations in it as they stand. The standard says of each abbreviation what it stands
for. Here that is a theorem about what `Derives` is made of, for every grammar and every text.
-/

namespace EcmaParse.Grammar.ConventionsTest
open Ecma Ecma.Notation

variable {G : Prods} {lv : Level} {R : Reading} {env : Name → Bool}

/-! ## The grammars (§5.1.3) -/

/-- The nonterminals that a symbol refers to. -/
def refersTo : Symbol → List Name
  | .nonterminal nt _ | .lookaheadNonterminal _ nt => [nt]
  | .opt s => refersTo s
  | .butNot s excluded => refersTo s ++ excluded.flatMap fun | .nonterminal nt _ => [nt] | _ => []
  | _ => []

/-- spec 015 FR1 (§5.1.3): "Productions of the numeric string grammar … are never used for parsing source text": no production of the other grammars
refers to one of them, and |StringNumericLiteral| is no goal symbol of source text. -/
theorem numeric_strings_are_apart : Ecma.Gen.Es2026.productions.toList.all (fun (_, p) => p.kind == .numericString ||
    p.alternatives.all fun a => a.symbols.all fun s => (refersTo s).all fun nt =>
      match Ecma.Gen.Es2026.productions.find? nt with
      | some q => q.kind != .numericString
      | none => false) = true ∧
    (Ecma.Gen.Es2026.productions.find? n%"StringNumericLiteral").map (·.kind) = some .numericString := by decide +kernel

/-! ## Terminal symbols (§5.1.5.1) -/

/-- spec 015 FR1 (§5.1.5.1): "In grammars whose terminal symbols are individual Unicode code points …, a contiguous run of multiple fixed-width code
points appearing in a production is a simple shorthand for the same sequence of code points, written as standalone terminal symbols": what comes
after the run is reached with the same trees, which `textTree` keeps as one terminal. -/
theorem run_of_code_points : ∀ (cs : List Nat) (ps : List Part) (j i : Nat) (ks ks' : List Raw),
    Parts G lv R env (cs.map (fun c => .elem (.char c)) ++ ps) j i ks ks' ↔
      ∃ rs, ReadsText R cs j rs ∧ Parts G lv R env ps (j + cs.length) i (rs.reverse ++ ks) ks'
  | [], ps, j, i, ks, ks' => by simp [ReadsText]
  | c :: cs, ps, j, i, ks, ks' => by
    have more (n : Nat) : j + 1 + n = j + (n + 1) := by omega
    constructor
    · intro h
      cases h with
      | elem hr h =>
        obtain ⟨rs, h₁, h₂⟩ := (run_of_code_points cs ps _ i _ ks').1 h
        exact ⟨_ :: rs, ⟨_, rs, hr, h₁, rfl⟩, by simpa [more] using h₂⟩
    · rintro ⟨_, ⟨r, rs, hr, h₁, rfl⟩, h₂⟩
      exact .elem hr ((run_of_code_points cs ps _ i _ ks').2 ⟨rs, h₁, by simpa [more] using h₂⟩)

/-- spec 015 FR1 (§5.1.5.1): "In contrast, in the syntactic grammar, a contiguous run of fixed-width code points is a single terminal symbol", and
"certain terminal symbols (e.g. |IdentifierName| and |RegularExpressionLiteral|) are shown in italics, as they refer to the nonterminals of the same
name in the lexical grammar". -/
theorem tokens (cs : List Nat) (nt : Name) (args : List Arg) (p : Production) (h : G.find? nt = some p) (hp : p.kind = .lexical) :
    readSymbol G .tokens (.terminal cs) = some [.elem (.word cs)] ∧
    readSymbol G .tokens (.nonterminal nt args) = some [.elem (.token nt [])] := by
  constructor
  · rfl
  · simp only [readSymbol, h, hp]

/-! ## Productions, and alternatives in one line (§5.1.5.2, §5.1.5.5) -/

/-- spec 015 FR1 (§5.1.5.2): "One or more alternative right-hand sides for the nonterminal then follow": an instance of a nonterminal is what one of
its alternatives derives. -/
theorem alternatives {nt : Name} {mask j i : Nat} {t : Raw} : Derives G lv R nt mask j i t ↔ ∃ p, G.find? nt = some p ∧
    ∃ a ∈ p.alternatives, ∃ qs ks, readAlternative G lv p mask a = some qs ∧ Parts G lv R (isSet p.params mask) qs j i [] ks ∧
      t = .node a.id mask ks.reverse := by
  constructor
  · rintro ⟨p, a, qs, ks, h₁, h₂, h₃, h₄, h₅⟩; exact ⟨p, h₁, a, h₂, qs, ks, h₃, h₄, h₅⟩
  · rintro ⟨p, h₁, a, h₂, qs, ks, h₃, h₄, h₅⟩; exact ⟨p, a, qs, ks, h₁, h₂, h₃, h₄, h₅⟩

/-- The terminals of a production whose alternatives are one terminal each. -/
def terminals (nt : Name) : Option (List (List Nat)) :=
  (Ecma.Gen.Es2026.productions.find? nt).bind fun p => allSome (fun a => match a.guards, a.symbols with
    | [], [.terminal cs] => some cs
    | _, _ => none) p.alternatives

/-- spec 015 FR1 (§5.1.5.5): "When the words “one of” follow the colon(s) in a grammar definition, they signify that each of the terminal symbols on
the following line or lines is an alternative definition": |NonZeroDigit| has nine alternatives, with one digit each. -/
theorem one_of : terminals n%"NonZeroDigit" = some [[0x31], [0x32], [0x33], [0x34], [0x35], [0x36], [0x37], [0x38], [0x39]] := by decide +kernel

/-! ## Optional symbols (§5.1.5.3) -/

/-- spec 015 FR1 (§5.1.5.3): "The alternative containing the optional symbol actually specifies two right-hand sides, one that omits the optional
element and one that includes it." -/
theorem optional {p : Part} {ps : List Part} {j i : Nat} {ks ks' : List Raw} : Parts G lv R env (.opt p :: ps) j i ks ks' ↔
    Parts G lv R env ps j i (.absent :: ks) ks' ∨ Parts G lv R env (p :: ps) j i ks ks' := by
  constructor
  · intro h
    cases h with
    | absent h => exact .inl h
    | present h => exact .inr h
  · rintro (h | h)
    · exact .absent h
    · exact .present h

/-! ## Parameters (§5.1.5.4) -/

/-- The parameters that are set in `on`, as the bits of a number. -/
def maskOf (on : Name → Bool) : List Name → Nat
  | [] => 0
  | p :: ps => (if on p then 1 else 0) + 2 * maskOf on ps

theorem isSet_bits (b : Bool) (m : Nat) (q : Name) (qs : List Name) (p : Name) :
    isSet (q :: qs) ((if b then 1 else 0) + 2 * m) p = if Nat.beq p q then b else isSet qs m p := by
  have low : ((if b then 1 else 0) + 2 * m) % 2 = if b then 1 else 0 := by split <;> omega
  have high : ((if b then 1 else 0) + 2 * m) / 2 = m := by split <;> omega
  simp only [isSet, low, high]
  cases Nat.beq p q <;> cases b <;> rfl

/-- spec 015 FR1 (§5.1.5.4): "A parameterized production is shorthand for a set of productions defining all combinations of the parameter names": each
way to set the n parameters is an instance, and the instances are the numbers below 2^n. -/
theorem combinations (on : Name → Bool) : ∀ ps : List Name, maskOf on ps < 2 ^ ps.length ∧ ∀ p ∈ ps, isSet ps (maskOf on ps) p = on p
  | [] => ⟨by simp [maskOf], by simp⟩
  | q :: qs => by
    obtain ⟨h₁, h₂⟩ := combinations on qs
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [maskOf, List.length_cons, Nat.pow_succ]; split <;> omega
    · rw [maskOf, isSet_bits]
      cases h : Nat.beq p q with
      | true => obtain rfl := Nat.eq_of_beq_eq_true h; rfl
      | false =>
        have hne : p ≠ q := fun e => by subst e; simp [Nat.beq_refl] at h
        exact h₂ p ((List.mem_cons.1 hp).resolve_left hne)

/-- spec 015 FR1 (§5.1.5.4): what a reference to a nonterminal sets: `[+P]` sets the parameter, `[~P]` does not, "Prefixing a parameter name with “?” on
a right-hand side nonterminal reference makes that parameter value dependent upon the occurrence of the parameter name on the reference to the
current production's left-hand side symbol", and one that the reference does not name is not set. -/
theorem references (args : List Arg) : ∀ (ps : List Name), ∀ p ∈ ps, isSet ps (argMask env args ps) p =
    match args.find? (fun a => Nat.beq p a.param) with
    | some ⟨_, .set⟩ => true
    | some ⟨_, .unset⟩ => false
    | some ⟨_, .same⟩ => env p
    | none => false
  | q :: qs, p, hp => by
    rw [argMask, isSet_bits]
    cases h : Nat.beq p q with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h
      simp only [ite_true]
      induction args with
      | nil => rfl
      | cons a as ih =>
        obtain ⟨x, mode⟩ := a
        simp only [argValue, List.find?_cons]
        cases Nat.beq p x with
        | true => cases mode <;> rfl
        | false => simpa using ih
    | false =>
      have hne : p ≠ q := fun e => by subst e; simp [Nat.beq_refl] at h
      exact references args qs p ((List.mem_cons.1 hp).resolve_left hne)

/-- spec 015 FR1 (§5.1.5.4): "If a right-hand side alternative is prefixed with “[+parameter]” that alternative is only available if the named
parameter was used in referencing the production's nonterminal symbol", and one with “[~parameter]” only if it "was not used". -/
theorem prefixes (p : Production) (mask : Nat) (a : Alternative) : (∀ g ∈ a.guards, isSet p.params mask g.2 = g.1) ∨
    readAlternative G lv p mask a = none := by
  cases h : available (isSet p.params mask) a.guards with
  | true => exact .inl fun g hg => by simpa using List.all_eq_true.1 h g hg
  | false => exact .inr (by simp [readAlternative, h])

/-! ## Restrictions (§5.1.5.6 to §5.1.5.9) -/

/-- spec 015 FR1 (§5.1.5.6): "If the phrase “[empty]” appears as the right-hand side of a production, it indicates that the production's right-hand
side contains no terminals or nonterminals": it has no parts, and derives nothing. -/
theorem empty {j i : Nat} {ks ks' : List Raw} : readSymbols G lv [] = some [] ∧ (Parts G lv R env [] j i ks ks' ↔ j = i ∧ ks = ks') := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .nil

/-- spec 015 FR1 (§5.1.5.7): a production with a restriction "may only be used if" the restriction holds where it stands, and it takes nothing from
the text. -/
theorem restriction {c : Check} {ps : List Part} {j i : Nat} {ks ks' : List Raw} :
    Parts G lv R env (.check c :: ps) j i ks ks' ↔ R.holds j c ks ∧ Parts G lv R env ps j i ks ks' := by
  constructor
  · intro h; cases h with | check h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩; exact .check h₁ h₂

/-- spec 015 FR1 (§5.1.5.7), in the lexical grammar: "“[lookahead ∈ _set_]” … indicates that the production may only be used if some element of _set_ is
a prefix of the immediately following token sequence", and "“[lookahead ∉ _set_]” indicates that the production may only be used if no element of
_set_ is" one. "[lookahead = _seq_]" and "[lookahead ≠ _seq_]" are those with one element. -/
theorem lookahead (U : Unicode) (cs : List Ch) (j : Nat) (seqs : List (List Ahead)) (ks : List Raw) :
    ((lexReading U cs).holds j (.lookahead true seqs) ks ↔ ∃ s ∈ seqs, comesNext U s (cs.drop j) = true) ∧
    ((lexReading U cs).holds j (.lookahead false seqs) ks ↔ ¬ ∃ s ∈ seqs, comesNext U s (cs.drop j) = true) := by
  simp [lexReading, lexHolds]

/-- What `comesNext` says of a sequence of code points: it is a prefix of the text. -/
theorem comesNext_iff (U : Unicode) : ∀ (s : List Nat) (cs : List Ch),
    comesNext U (s.map fun c => .elem (.char c)) cs = true ↔ s <+: cs.map (·.cp)
  | [], cs => by simp [comesNext]
  | c :: s, [] => by simp [comesNext]
  | c :: s, d :: cs => by
    simp only [List.map_cons, comesNext, Bool.and_eq_true, comesNext_iff U s cs, Elem.holds, Nat.beq_eq, List.cons_prefix_cons]
    exact and_congr_left fun _ => eq_comm

/-- A production of the lexical grammar without parameters, with its alternatives. -/
def production (nt : Name) (alternatives : List (Name × List Symbol)) : Name × Production :=
  (nt, { nt, kind := .lexical, params := [], alternatives := alternatives.map fun (id, symbols) => { id, guards := [], symbols } })

/-- The text's example of lookahead restrictions: a set of texts, and a nonterminal that stands for one. -/
def example_ : Prods := .ofEntries [
  production n%"DecimalDigit" [
    (n%"DecimalDigit.1", [.terminal [0x30]]), (n%"DecimalDigit.2", [.terminal [0x31]]), (n%"DecimalDigit.3", [.terminal [0x32]]),
    (n%"DecimalDigit.4", [.terminal [0x33]]), (n%"DecimalDigit.5", [.terminal [0x34]]), (n%"DecimalDigit.6", [.terminal [0x35]]),
    (n%"DecimalDigit.7", [.terminal [0x36]]), (n%"DecimalDigit.8", [.terminal [0x37]]), (n%"DecimalDigit.9", [.terminal [0x38]]),
    (n%"DecimalDigit.10", [.terminal [0x39]])],
  production n%"DecimalDigits" [(n%"DecimalDigits.1", [.nonterminal n%"DecimalDigit" []]),
    (n%"DecimalDigits.2", [.nonterminal n%"DecimalDigits" [], .nonterminal n%"DecimalDigit" []])],
  production n%"LookaheadExample" [
    (n%"LookaheadExample.1", [.terminal [0x6E],
      .lookahead false [[.terminal [0x31]], [.terminal [0x33]], [.terminal [0x35]], [.terminal [0x37]], [.terminal [0x39]]],
      .nonterminal n%"DecimalDigits" []]),
    (n%"LookaheadExample.2", [.nonterminal n%"DecimalDigit" [], .lookaheadNonterminal false n%"DecimalDigit"])]]

compile_grammar compiled := example_, .codePoints, [(n%"LookaheadExample", 0)]

/-- No terminal here is a set of code points. -/
def none_ : Unicode := ⟨fun _ => false, fun _ => false, fun _ => false, 0⟩

compile_lexer reader := compiled, none_

/-- How many code points at the start of a text are an instance of |LookaheadExample|, 0 when none are. -/
def reads (text : Utf16) : Option Nat :=
  match compiled.tables.instId n%"LookaheadExample" 0 with
  | some id => match reader.longest (reader.goal id []) (decode 0 text.units) with
    | .ok m => some ((m.map (·.st.i)).getD 0)
    | _ => none
  | none => none

/-- spec 015 FR1 (§5.1.5.7): the example "matches either the letter `n` followed by one or more decimal digits the first of which is even, or a decimal
digit not followed by another decimal digit". -/
theorem lookahead_example :
    [reads u%"n2", reads u%"n0135x", reads u%"n12", reads u%"n", reads u%"7", reads u%"7n", reads u%"72"] =
      [some 2, some 5, some 0, some 0, some 1, some 1, some 0] := by decide +kernel

/-- spec 015 FR1 (§5.1.5.9), in the lexical grammar: "The right-hand side of a production may specify that certain expansions are not permitted by using
the phrase “but not” and then indicating the expansions to be excluded": the text of the last symbol is none of those. -/
theorem butNot (U : Unicode) (cs : List Ch) (j : Nat) (texts : List (List Elem)) (k : Raw) (ks : List Raw) :
    (lexReading U cs).holds j (.butNot texts) (k :: ks) ↔ ¬ ∃ t ∈ texts, describes U t (k.cps []) = true := by
  simp [lexReading, lexHolds]

end EcmaParse.Grammar.ConventionsTest
