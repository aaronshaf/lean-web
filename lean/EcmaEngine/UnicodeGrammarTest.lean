import Ecma.Gen.Es2026.AnnexB.Program
import EcmaEngine.Everywhere

/-!
# The grammar and the rules of Unicode patterns, with Annex B and without

How `UnicodePatternsTest` compares them: the goals that |Pattern| reaches with [+UnicodeMode], what their alternatives say, and what the rules say of each alternative. -/

namespace EcmaEngine.UnicodePatternsTest

open Ecma Ecma.Notation

/-! ## The grammar -/

/-- A nonterminal with the grammatical parameters that are set for it, in the order of its production. -/
abbrev Goal := Name × List Name

/-- A nonterminal with those of some parameters that its production in `P` has. -/
def goal (P : Notation.Program) (x : Name) (set : List Name) : Goal :=
  (x, match P.productions.find? x with | some p => p.params.filter set.contains | none => [])

/-- What a nonterminal of a right-hand side is, for the parameters `on` of the production that it stands in (§5.1.5.4). -/
def goalOf (P : Notation.Program) (on : List Name) (x : Name) (args : List Arg) : Goal :=
  goal P x (args.filterMap fun a => match a.mode with
    | .set => some a.param
    | .unset => none
    | .same => if on.contains a.param then some a.param else none)

mutual
/-- A symbol as numbers, with nothing left out: each kind of symbol has its own in front. A nonterminal has those of its parameters with it that its production in `Q` has. -/
def said (P Q : Notation.Program) (on : List Name) : Symbol → List Nat
  | .terminal text => 0 :: text.length :: text
  | .nonterminal x args => let (x, set) := goal Q x (goalOf P on x args).2; 1 :: x :: set.length :: set
  | .opt s => 2 :: said P Q on s
  | .butNot s excluded => 3 :: excluded.length :: (said P Q on s ++ allSaid P Q on excluded)
  | .descriptive d => 4 :: ofPhrase d
  | .noLineTerminator => [5]
  | .lookahead mustMatch sequences => 6 :: mustMatch.toNat :: sequences.length :: ofSequences P Q on sequences
  | .lookaheadNonterminal mustMatch x => [7, mustMatch.toNat, x]
  | .onlyIf c => 8 :: ofCondition c
def allSaid (P Q : Notation.Program) (on : List Name) : List Symbol → List Nat
  | [] => []
  | s :: ss => said P Q on s ++ allSaid P Q on ss
def ofSequences (P Q : Notation.Program) (on : List Name) : List (List Symbol) → List Nat
  | [] => []
  | ss :: more => ss.length :: (allSaid P Q on ss ++ ofSequences P Q on more)
def ofPhrase : Descriptive → List Nat
  | .anyCodePoint => [0]
  | .idStart => [1]
  | .idContinue => [2]
  | .spaceSeparator => [3]
  | .interval lo hi => [4, lo, hi]
def ofCondition : OnlyIf → List Nat
  | .valueAtMost x n => [0, x, n]
  | .valueAbove x n => [1, x, n]
  | .valueIn x lo hi => [2, x, lo, hi]
  | .valueNotIn x lo hi => [3, x, lo, hi]
  | .groupExists x => [4, x]
end

/-- The nonterminals in a symbol. -/
def goalsIn (P : Notation.Program) (on : List Name) : Symbol → List Goal
  | .nonterminal x args => [goalOf P on x args]
  | .opt s => goalsIn P on s
  | .butNot s excluded => goalsIn P on s ++ ofAll excluded
  | .lookahead _ sequences => ofEach sequences
  | .lookaheadNonterminal _ x => [(x, [])]
  | _ => []
where
  ofAll : List Symbol → List Goal
    | [] => []
    | s :: ss => goalsIn P on s ++ ofAll ss
  ofEach : List (List Symbol) → List Goal
    | [] => []
    | ss :: more => ofAll ss ++ ofEach more

/-- The alternatives that a goal has: those whose guards allow its parameters. -/
def alternatives (P : Notation.Program) (g : Goal) : List Alternative := match P.productions.find? g.1 with
  | some p => p.alternatives.filter fun a => a.guards.all fun (isSet, x) => isSet == g.2.contains x
  | none => []

/-- All goals that some goals reach, at most `fuel` of them; *none* when there are more. -/
def reached (P : Notation.Program) : (fuel : Nat) → (todo seen : List Goal) → Option (List Goal)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | n + 1, g :: todo, seen => match seen.contains g with
    | true => reached P n todo seen
    | false => reached P n ((alternatives P g).flatMap (fun a => a.symbols.flatMap (goalsIn P g.2)) ++ todo) (g :: seen)

/-- What the alternatives of a goal say, each with the parameters that the productions of `Q` have. -/
def saidBy (P Q : Notation.Program) (g : Goal) : List (Name × List Nat) := (alternatives P g).map fun a => (a.id, allSaid P Q g.2 a.symbols)

abbrev main : Notation.Program := Ecma.Gen.Es2026.program
abbrev annex : Notation.Program := Ecma.Gen.Es2026.AnnexB.program

/-- The goal symbols of ParsePattern (§22.2.3.4) for the flags `u` and `v`. -/
def starts : List Goal := [(n%"Pattern", [n%"UnicodeMode", n%"NamedCaptureGroups"]), (n%"Pattern", [n%"UnicodeMode", n%"UnicodeSetsMode", n%"NamedCaptureGroups"])]

/-- All goals of Unicode patterns in the grammar of a program. -/
def goals (P : Notation.Program) : Option (List Goal) := reached P 1000 starts []

/-- Whether what some goals reach in `B` is what they reach in `A`, but for parameters that a production has only in `B`, each with as many alternatives and the same ones. In what order they stand says nothing
here: a Unicode pattern has one parse at most. -/
def isSameGrammar (A B : Notation.Program) (from_ : List Goal) : Bool := match reached A 1000 from_ [], reached B 1000 from_ [] with
  | some gs, some gs' => gs.all (fun g => gs'.any fun g' => goal A g'.1 g'.2 == g) && gs'.all fun g' =>
      let g := goal A g'.1 g'.2
      gs.contains g && (alternatives B g').length == (alternatives A g).length &&
        (saidBy A A g).all fun (_, says) => (saidBy B A g').any fun (_, says') => says == says'
  | _, _ => false

/-! ## The rules -/

mutual
/-- Whether two types are the same. -/
def ty : Ty → Ty → Bool
  | .any, .any | .undefined, .undefined | .null, .null | .boolean, .boolean | .string, .string | .symbol, .symbol | .number, .number | .bigint, .bigint | .object, .object => true
  | .kind k, .kind l => k == l
  | .lit v, .lit w => v == w
  | .record x, .record y | .node x, .node y | .errorObject x, .errorObject y | .withSlot x, .withSlot y => Nat.beq x y
  | .recordWith fs ts, .recordWith gs us => fs == gs && tys ts us
  | .listOf t, .listOf u | .nonEmptyListOf t, .nonEmptyListOf u => ty t u
  | .completion k t, .completion l u => k == l && ty t u
  | .either ts, .either us => tys ts us
  | .butNot t t', .butNot u u' => ty t u && ty t' u'
  | .interval t lo hi, .interval u lo' hi' => ty t u && lo == lo' && hi == hi'
  | _, _ => false
def tys : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => ty t u && tys ts us
  | _, _ => false
end

def params : List Param → List Param → Bool
  | [], [] => true
  | p :: ps, q :: qs => Nat.beq p.name q.name && p.mode == q.mode && ty p.type q.type && params ps qs
  | _, _ => false

mutual
/-- Whether two expressions say the same of a Unicode pattern: the first one is the annex's. -/
def expr : Expr → Expr → Bool
  -- There is no |ExtendedAtom| in a Unicode pattern (`no_extended_atoms`).
  | .prim .listConcat [a, .prim .nodesIn [.lit (.nonterminal x), _]], b => Nat.beq x n%"ExtendedAtom" && expr a b
  -- CharacterRangeOrUnion(_rer_, _A_, _B_) returns CharacterRange(_A_, _B_) when _rer_ has a Unicode flag (`ranges_of_unicode_patterns`).
  | .call f [_, a, b], .call g [c, d] => Nat.beq f n%"CharacterRangeOrUnion" && Nat.beq g n%"CharacterRange" && expr a c && expr b d
  | .var x, .var y => Nat.beq x y
  | .lit v, .lit w => v == w
  | .thisValue, .thisValue | .newTarget, .newTarget | .thisNode, .thisNode => true
  | .child x n, .child y m => Nat.beq x y && n == m
  | .list xs, .list ys => exprs xs ys
  | .record s fs xs, .record t gs ys => Nat.beq s t && fs == gs && exprs xs ys
  | .field a f, .field b g => expr a b && Nat.beq f g
  | .index a i, .index b j => expr a b && expr i j
  | .call f xs, .call g ys => Nat.beq f g && exprs xs ys
  | .method a m xs, .method b n ys | .internalMethod a m xs, .internalMethod b n ys | .sdo m a xs, .sdo n b ys => Nat.beq m n && expr a b && exprs xs ys
  | .apply f xs, .apply g ys => expr f g && exprs xs ys
  | .prim p xs, .prim q ys => p == q && exprs xs ys
  | .find x xs c, .find y ys d => Nat.beq x y && expr xs ys && cond c d
  | .returnIfAbrupt a, .returnIfAbrupt b | .mustBeNormal a, .mustBeNormal b => expr a b
  | .closure j ps cs ss, .closure k qs ds ts => j == k && params ps qs && cs == ds && steps ss ts
  | _, _ => false
def exprs : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => expr a b && exprs as bs
  | _, _ => false
def cond : Cond → Cond → Bool
  | .is a b, .is c d | .contains a b, .contains c d => expr a c && expr b d
  | .isOneOf a bs, .isOneOf c ds => expr a c && exprs bs ds
  | .isA a t, .isA b u => expr a b && ty t u
  | .compare o a b, .compare p c d => o == p && expr a c && expr b d
  | .not c, .not d => cond c d
  | .and cs, .and ds | .or cs, .or ds => conds cs ds
  | .implies a b, .implies c d => cond a c && cond b d
  | .isPresent a, .isPresent b => expr a b
  | .hasField a f, .hasField b g | .hasSlot a f, .hasSlot b g | .hasInternalMethod a f, .hasInternalMethod b g => expr a b && Nat.beq f g
  | .exists_ x a c, .exists_ y b d | .forall_ x a c, .forall_ y b d | .existsOne x a c, .existsOne y b d => Nat.beq x y && expr a b && cond c d
  -- “Atom :: `(` GroupSpecifier? Disjunction `)`” or the same of |ExtendedAtom| (§B.1.2.2).
  | .isInstanceOf a as, .isInstanceOf b bs => expr a b && as.filter (fun p => !Nat.beq p.alt n%"ExtendedAtom.5") == bs
  | .pred p xs, .pred q ys => p == q && exprs xs ys
  | _, _ => false
def conds : List Cond → List Cond → Bool
  | [], [] => true
  | c :: cs, d :: ds => cond c d && conds cs ds
  | _, _ => false
def step : Step → Step → Bool
  | .let_ p x a, .let_ q y b => Nat.beq p q && Nat.beq x y && expr a b
  | .lets p xs a, .lets q ys b => Nat.beq p q && xs == ys && expr a b
  | .set p a b, .set q c d => Nat.beq p q && expr a c && expr b d
  | .if_ p c ss ts, .if_ q d us vs => Nat.beq p q && cond c d && steps ss us && steps ts vs
  | .while_ p c ss, .while_ q d ts | .until_ p c ss, .until_ q d ts => Nat.beq p q && cond c d && steps ss ts
  | .repeat_ p ss, .repeat_ q ts => Nat.beq p q && steps ss ts
  | .forEach p x a ss, .forEach q y b ts => Nat.beq p q && Nat.beq x y && expr a b && steps ss ts
  | .return_ p a, .return_ q b | .perform p a, .perform q b => Nat.beq p q && expr a b
  | .throw_ p x, .throw_ q y => Nat.beq p q && Nat.beq x y
  | .assert p c, .assert q d => Nat.beq p q && cond c d
  | .claim p, .claim q | .break_ p, .break_ q | .continue_ p, .continue_ q | .note p, .note q => Nat.beq p q
  | .act p a xs, .act q b ys => Nat.beq p q && a == b && exprs xs ys
  | _, _ => false
def steps : List Step → List Step → Bool
  | [], [] => true
  | s :: ss, t :: ts => step s t && steps ss ts
  | _, _ => false
end

def body : Body → Body → Bool
  | .steps ss, .steps ts | .hostDefault ss, .hostDefault ts => steps ss ts
  | .hostDefined, .hostDefined | .untranscribed, .untranscribed => true
  | _, _ => false

/-- The same of two algorithms, whatever their names and the clauses that they are in are. -/
def alg (a b : Alg) : Bool :=
  a.kind == b.kind && a.receiver == b.receiver && params a.params b.params && ty a.returns b.returns && a.completion == b.completion && a.skipReturnChecks == b.skipReturnChecks &&
    a.quantities == b.quantities && body a.body b.body

/-- The rules of each syntax-directed operation for an alternative. -/
def rulesOf (P : Notation.Program) (alt : Name) : List (Name × List SdoCase) := P.sdos.toList.map fun (op, sdo) => (op, (sdo.rules.find? alt).getD [])

def cases : List SdoCase → List SdoCase → Bool
  | [], [] => true
  | c :: cs, d :: ds => c.optionals == d.optionals && alg c.alg d.alg && cases cs ds
  | _, _ => false

/-- Whether two early error rules say the same: “… and this production has a [UnicodeMode] parameter” (§B.1.2.1) adds nothing for a goal that has it. It is the first parameter of the
productions that have this rule. -/
def rule (g : Goal) : EarlyRule → EarlyRule → Bool
  | .syntaxErrorIf (.and [c, .pred .hasParameter [.thisNode, .lit (.math 0 1)]]), .syntaxErrorIf d => g.2.head? == some n%"UnicodeMode" && cond c d
  | .syntaxErrorIf c, .syntaxErrorIf d => cond c d
  | .mustCover a x, .mustCover b y => expr a b && Nat.beq x y
  | .when c r, .when d r' => cond c d && rule g r r'
  | _, _ => false

def rules (g : Goal) : List EarlyRule → List EarlyRule → Bool
  | [], [] => true
  | r :: rs, r' :: rs' => rule g r r' && rules g rs rs'
  | _, _ => false

def errors (g : Goal) : List EarlyCase → List EarlyCase → Bool
  | [], [] => true
  | c :: cs, d :: ds => c.optionals == d.optionals && rules g c.rules d.rules && errors g cs ds
  | _, _ => false

/-- Whether the rules of `B` for the alternatives of some goals are those of `A` for the ones that say the same. -/
def hasSameRules (A B : Notation.Program) (gs : List Goal) : Bool := gs.all fun g => (saidBy B A g).all fun (alt, says) =>
  match (saidBy A A (goal A g.1 g.2)).find? (·.2 == says) with
  | some (alt', _) => ((rulesOf B alt).zip (rulesOf A alt')).all (fun ((op, cs), (op', ds)) => Nat.beq op op' && cases cs ds) &&
      errors g ((B.earlyErrors.find? alt).getD []) ((A.earlyErrors.find? alt').getD [])
  | none => false

/-- Whether an operation of the annex has the same parameters and the same result, and does the same for an alternative that has no rule. -/
def hasSameHeader (a b : Sdo) : Bool := params a.params b.params && ty a.returns b.returns && a.completion == b.completion && match a.otherwise, b.otherwise with
  | none, none => true
  | some x, some y => alg x y
  | _, _ => false

/-- The goals of the annex's Unicode patterns from the `16 * i`-th on, 16 of them. -/
def part (i : Nat) : List Goal := (((goals annex).getD []).drop (16 * i)).take 16

end EcmaEngine.UnicodePatternsTest
