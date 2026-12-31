import Unicode.Collation.Tailored
import Unicode.Gen.Roots

/-!
# Tests of tailorings

The rules of UTS #35 Part 5 on small examples: how each kind of them changes the order, prefixes beside contractions, and the settings.
The kernel cannot run hash maps in reasonable time, so these are checked by compiled code, as the suites are.
-/

namespace Unicode.Collation

open Tailored

/-- The latest root collation. -/
def latestRoot : RootData := root49_1

def pointsOfText (s : String) : List Nat := s.toList.map Char.toNat

/-- A collator for a text with rules, on the latest root. -/
def collator (rules : String) : Except String TailoredCollator := do
  let some db := latestRoot.database? | throw "no database"
  let rules ← (Rules.read db rules).mapError (·.why)
  let (table, options) ← tailoring latestRoot (fun tag => .error s!"nothing is called {tag}") rules
  return { table, options }

/-- Strings with the relation between each two of them, at which level they differ: `a <₁ b` is `[("a", none), ("b", some .primary)]`. -/
def levelOf (c : TailoredCollator) (a b : String) : Option (Nat × Ordering) :=
  let (a, b) := (c.keyLevels (pointsOfText a), c.keyLevels (pointsOfText b))
  ((List.range a.length).zip (a.zip b)).findSome? fun (n, a, b) => if a == b then none else some (n + 1, Ord.compare a b)

/-- Whether strings are in this order by some rules, each two of them different at the level that stands between them; 0 is for two that are the same. -/
def isInOrder (rules : String) (first : String) (rest : List (Nat × String)) : Bool :=
  match collator rules with
  | .error _ => false
  | .ok c => (rest.foldl (init := (true, first)) fun (isRight, before) (level, own) =>
      (isRight && (match levelOf c before own with | none => level == 0 | some (n, o) => n == level && o == .lt), own)).1

/-- Whether a text with rules is refused. -/
def isRefused (rules : String) : Bool := !(collator rules).toBool

/-- spec 061 FR5 (UTS #35 Part 5, `#Orderings`): each operator puts a string behind another one with a difference at its level, `=` with none, and a later rule finds what the ones before it
have made. -/
def eachOperator : Bool :=
  isInOrder "&a<b2" "a" [(1, "b2"), (1, "b")] && isInOrder "&a<<z2" "a" [(2, "z2")] && isInOrder "&a<<<z2" "a" [(3, "z2")] &&
  isInOrder "&v=w" "v" [(0, "w"), (1, "x")] && isInOrder "[strength 4]&k<<<<q" "k" [(4, "q"), (1, "l")] &&
  isInOrder "&a<g &a<h<k" "a" [(1, "h"), (1, "k"), (1, "g"), (1, "b")] && isInOrder "&a<g &a<h<k &h<<g" "a" [(1, "h"), (2, "g"), (1, "k"), (1, "b")] &&
  isInOrder "&b<q<<<Q &a<x<<<X<<q<<<Q<z" "a" [(1, "x"), (3, "X"), (2, "q"), (3, "Q"), (1, "z"), (1, "b")] &&
  isInOrder "&b<q &q<<<Q &a<x &x<<<X &X<<q &q<<<Q &Q<z" "a" [(1, "x"), (3, "X"), (2, "q"), (3, "Q"), (1, "z"), (1, "b")]

/-- spec 061 FR5 (`#Orderings`, `#Contractions`, `#Expansions`): lists with `*`, ranges in them, strings of more than one character, and expansions both ways. -/
def listsAndStrings : Bool :=
  isInOrder "&a<*q-sxy" "a" [(1, "q"), (1, "r"), (1, "s"), (1, "x"), (1, "y"), (1, "b")] && isRefused "&a<*b-d-g" && isRefused "&a<*ä" &&
  isInOrder "&k<ch" "k" [(1, "ch"), (1, "l")] && isInOrder "&k<ch" "cg" [(1, "ci")] &&
  isInOrder "&ae<x" "ae" [(1, "x"), (1, "af")] && isInOrder "&a<z/e" "ae" [(1, "ay"), (1, "z"), (1, "b")] &&
  isInOrder "&ae=x &x<w" "ae" [(0, "x"), (1, "w"), (1, "af")]

/-- spec 061 FR5 (`#Context_Sensitive_Mappings`): a prefix counts what was read already, the longest one that has a string for what comes is taken, and without one the mapping without a prefix. -/
def prefixes : Bool :=
  let rules := "&d=ch &u=p|c &v=p|ci &w=p|c\u0302 &x=op|ck"
  isInOrder rules "ch" [(0, "d")] && isInOrder rules "pc" [(0, "pu")] && isInOrder rules "pci" [(0, "pv")] && isInOrder rules "pch" [(0, "puh")] &&
  isInOrder rules "pc\u0302" [(0, "pw")] && isInOrder rules "pc\u0323\u0302" [(0, "pw\u0323")] && isInOrder rules "opck" [(0, "opx")] && isInOrder rules "opch" [(0, "opuh")] &&
  -- Without the mapping for `p|c`, the contraction comes again.
  isInOrder "&d=ch &v=p|ci" "pch" [(0, "pd")] &&
  -- What is read as a contraction is a prefix, too.
  isInOrder "&y=op &z=p|x" "opx" [(0, "yz")] && isInOrder "&y=op &z=px" "opx" [(0, "yx")] &&
  isInOrder "&a<<<a|'-' &e<<<e|'-'" "aa" [(3, "a-")]

/-- spec 061 FR5 (`#Placing_Characters_Before_Others`, `#Logical_Reset_Positions`): the place in front of a string, and those that have names. -/
def positions : Bool :=
  isInOrder "&[before 1]b<z2" "az" [(1, "z2"), (1, "b")] && isInOrder "&[before 2]b<<z2" "a" [(1, "z2"), (2, "b")] && isInOrder "&[before 3]b<<<z2" "a" [(1, "z2"), (3, "b")] &&
  isRefused "&[before 2]b<z2" && isRefused "&a" && isRefused "<a" &&
  isInOrder "&[last regular]<z2" "z" [(1, "z2"), (1, "一")] && isInOrder "&[first regular]<z2" "!" [(1, "z2"), (1, "a")] &&
  isInOrder "&[last tertiary ignorable]=z2" "a" [(0, "az2")] && isRefused "&[last trailing]<z2" && isRefused "&[no such position]<z2"

/-- spec 061 FR5 (`#Setting_Options`, `#Case_Parameters`, `#Script_Reordering`): the settings, and what an unknown one is. -/
def settings : Bool :=
  isInOrder "[strength 1]" "a" [(0, "Ä"), (1, "b")] && isInOrder "[strength 1][caseLevel on]" "a" [(0, "ä"), (2, "A"), (1, "b")] && isInOrder "[strength 2]" "a" [(0, "A"), (2, "ä")] &&
  isInOrder "[alternate shifted]" "ab" [(0, "a-b"), (0, "a b")] && isInOrder "[alternate shifted][strength 4]" "a b" [(4, "a-b"), (4, "ab")] &&
  isInOrder "[backwards 2]" "côte" [(2, "coté")] && isInOrder "" "coté" [(2, "côte")] && isInOrder "[caseFirst upper]" "A" [(3, "a")] && isInOrder "[caseFirst lower]" "a" [(3, "A")] &&
  isInOrder "[numericOrdering on]" "a2" [(1, "a10"), (1, "a010b")] && isInOrder "" "a10" [(1, "a2")] &&
  isInOrder "[reorder Grek Latn digit]" "α" [(1, "a"), (1, "1"), (1, "я")] && isInOrder "[reorder Zzzz digit]" "я" [(1, "1")] &&
  isInOrder "[alternate shifted][maxVariable space]" "ab" [(0, "a b"), ] && isInOrder "[alternate shifted][maxVariable space]" "a-b" [(1, "ab")] &&
  isRefused "[reorder Grek Grek]" && isRefused "[reorder]" && isRefused "[strength 7]" && isRefused "[maxVariable digit]" && isRefused "[noSuchSetting on]"

/-- spec 061 FR5 (`#Rules`): white space, comments, apostrophes and escapes. -/
def syntaxOfRules : Bool :=
  isInOrder "# a comment\n& a < z2 # and another one\n < z3" "a" [(1, "z2"), (1, "z3"), (1, "b")] && isInOrder "&a<'z 2'" "a" [(1, "z 2")] && isInOrder "&''<a" "'" [(1, "a")] &&
  isInOrder "&\\u0061<\\U0000007A2" "a" [(1, "z2"), (1, "b")] && isRefused "&a<z2]" && isRefused "&a<'z" && isRefused "&A < \uFFFE"

/-- spec 061 FR5 (`#Special_Purpose_Commands`): contractions that are turned off, and rules that are taken from elsewhere. -/
def commands : Bool :=
  isInOrder "&k<ch [suppressContractions [c]]" "cg" [(1, "ch"), (1, "ci")] && isRefused "[import de-u-co-phonebk]" &&
  ((do
    let some db := latestRoot.database? | throw "no database"
    let read (s : String) : Except String (List Rule) := (Rules.read db s).mapError RuleError.why
    let (table, options) ← tailoring latestRoot (fun tag => if tag == "x" then read "&a<z2" else .error "no") (← read "[import x]&z2<z3")
    let c : TailoredCollator := { table, options }
    return levelOf c "a" "z2" == some (1, Ordering.lt) && levelOf c "z2" "z3" == some (1, Ordering.lt) && levelOf c "z3" "b" == some (1, Ordering.lt)).toOption.getD false)

#guard eachOperator
#guard listsAndStrings
#guard prefixes
#guard positions
#guard settings
#guard syntaxOfRules
#guard commands

end Unicode.Collation
