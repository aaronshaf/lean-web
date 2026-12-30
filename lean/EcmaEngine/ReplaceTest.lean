import Ecma.Gen.Es2026.Clauses.StringObjects
import Ecma.Meta.Decide
import EcmaEngine.StepsTest

/-!
# Which RegExp `replace` asks

The kernel runs `String.prototype.replace` with each profile (spec 010 FR7, DIFFERENCES.md). What a RegExp gives is in
`tests/profiles/sticky-replace-from-the-start.js`.
-/

namespace EcmaEngine.ReplaceTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

/-- Which RegExp `replace` asks for a match, given one with these flags whose *"lastIndex"* has this value: 1 for that one, and 2 for a new
one. `isUnchanged` is what IsUnchangedForReplace says of it. Its own `Symbol.replace` is the one that the standard gives, or another one. -/
def asked (flags : Utf16) (lastIndex : Expr) (isUnchanged isOwn : Bool) : List End :=
  let regExp (x : Name) (number : Int) := object x [(n%"Number", num number), (n%"OriginalFlags", .lit (.string flags)),
    (n%"OriginalSource", .lit (.string u%"")), (n%"RegExpMatcher", none_)]
  let replace : Expr := .lit (.intrinsic n%"RegExp.prototype [ Symbol.replace ]")
  byProfile [Ecma.Gen.Es2026.«%String.prototype.replace%», completes n%"RequireObjectCoercible" [n%"argument"] (var n%"argument"),
      completes n%"GetMethod" [n%"V", n%"P"] (match isOwn with | true => replace | false => field n%"V" n%"Other"),
      gives n%"IsUnchangedForReplace" [n%"R"] (.lit (.bool isUnchanged)),
      gives n%"OrdinaryGetOwnProperty" [n%"O", n%"P"] (.record n%"Property Descriptor" [n%"Value"] [lastIndex]),
      { alg n%"RegExpCreate" [n%"P", n%"F"] (regExp n%"new" 2 ++ [.return_ 2 (var n%"new")]) with completion := true },
      completes n%"Call" [n%"F", n%"V", n%"argumentsList"] (field n%"V" n%"Number")]
    (main (.set 1 (.field (.field (var n%"realm") n%"Intrinsics") n%"RegExp.prototype [ Symbol.replace ]") (.prim .newObject [.list []]) ::
        .let_ 1 n%"other" (.prim .newObject [.list []]) :: .let_ 1 n%"none" (.prim .newObject [.list []]) ::
        object n%"R" [(n%"Number", num 1), (n%"OriginalFlags", .lit (.string flags)), (n%"OriginalSource", .lit (.string u%"")),
          (n%"RegExpMatcher", none_), (n%"Other", var n%"other")] ++ [
          .let_ 1 n%"F" (.prim .newBuiltinFunction [.lit (.algorithm n%"%String.prototype.replace%"), .list []])])
      (.prim .evaluateBuiltin [var n%"F", .lit (.string u%"abc"), .list [var n%"R", .lit (.string u%"-")], none_]))

/-- spec 010 FR7, spec 012 FR8 (§22.1.3.19, step 3.b.i, `sticky-replace-from-the-start`): with the flag `y` and without `g`, `replace` of
JavaScriptCore asks another RegExp, which begins at the start and whose *"lastIndex"* nobody sees. It asks the given one for the
other flags, for a *"lastIndex"* that is no Number, and once somebody has changed it; the others always do. -/
theorem replace_asks_another_regexp :
    let one : Expr := .lit (.number (.rational 1 1))
    asked u%"y" one true true = [1, 1, 2, 1, 1].map (.returns ∘ .integer) ∧
    [asked u%"gy" one true true, asked u%"g" one true true, asked u%"y" (.lit (.string u%"1")) true true,
      asked u%"y" one false true, asked u%"y" one true false] = .replicate 5 (.replicate 5 (.returns (.integer 1))) := by
  kernel_decides

end EcmaEngine.ReplaceTest
