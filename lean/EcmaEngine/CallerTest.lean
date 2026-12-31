import EcmaEngine.CallerInJavaScriptCoreTest
import EcmaEngine.CallerInSpiderMonkeyTest
import EcmaEngine.CallerInTest262Test
import EcmaEngine.CallerInV8Test

/-!
# Who called a function

The kernel runs the getter of `Function.prototype.caller` (DIFFERENCES.md, `caller-of-a-function`) for stacks of execution contexts, with each
profile, and as the proposal has it. What programs see is in `tests/profiles/caller-of-a-function.js` and `caller-through-functions.js`.
-/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

/-- spec 012 FR8, spec 002 FR1: the caller is the function that is not strict right below, *null* for a script and for a strict function, and what each engine
says for what stands in between. -/
theorem callers_by_engine :
    [answers [sloppy, sloppy], answers [.script], answers [], answers [strict, sloppy], answers [.replaced, sloppy], answers [.eval, sloppy], answers [.iterator, sloppy],
      answers [.function n%"GeneratorBody" false, sloppy], answers [.function n%"AsyncFunctionBody" false, sloppy], answers [.function n%"Initializer" true, sloppy],
      answers [.builtin n%"%Function.prototype.call%", sloppy], answers [.builtin n%"%Array.prototype.push%", sloppy], answers [.builtin n%"%Array.prototype.map%", sloppy],
      answers [.builtin n%"CreateResolvingFunctions#01", sloppy], answers [.builtin Callers.defaultConstructor, sloppy],
      answers [.eval, .builtin n%"%eval%", .eval, sloppy]] =
    [[some 0, some 0, some 0, some 0], [some (-1), some (-1), some (-1), some (-1)], [some (-1), some (-1), some (-1), some (-1)],
      [some (-1), some (-1), some (-1), some (-1)], [some 0, some 0, some 1, some 1], [some 1, some 1, some (-1), some 1], [some (-1), some 1, some (-1), some 1],
      [some 0, some (-1), some (-1), some (-1)], [some 0, some (-1), some (-1), some (-1)], [some (-1), some (-1), some 1, some (-1)],
      [some 1, some 1, some 1, some 1], [some 1, some 1, some (-1), some 1], [some (-1), some 1, some (-1), some 1],
      [some 0, some 1, some 1, some 1], [some (-1), some (-1), some 0, some (-1)], [some 3, some 3, some (-1), some 3]] := by
  decide +kernel

/-- spec 010 FR10 (`get-functionprototypecaller` of the proposal about `caller` and `arguments`): by its own steps the caller is the function right below, when it is not strict and neither a generator nor an
async function, and *null* for everything else, nor do they look past anything: not past `call`, nor past `eval`. No profile runs these steps to their end. -/
theorem callers_by_the_text :
    kinds.map (fun k => textAnswer [k, sloppy]) =
      [some (-1), some (-1), some (-1), some 0, some (-1), some (-1), some (-1), some (-1), some 1, some (-1), some (-1)] ∧
    textAnswer [] = some (-1) ∧ textAnswer [.function n%"AsyncFunctionBody" false, sloppy] = some (-1) := by
  decide +kernel

/-- spec 010 FR12 (§17.1): "the value of that property, as observed using [[Get]] or [[GetOwnProperty]], must not be a strict function object", and the getter "must never return a
strict function when called": whatever is below the function that is asked, two deep, with every profile that has a *"caller"*. -/
theorem never_a_strict_function : (stacks 2).all (fun s => (answers s).all (isAllowed s)) = true := by
  have h (p : Profile) (hp : allows p = true) (s : List Code) (hs : s ∈ stacks 2) : isAllowed s (answer p s) = true := List.all_eq_true.mp hp s hs
  refine List.all_eq_true.mpr fun s hs => ?_
  simp only [answers, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, h _ v8 s hs, h _ spidermonkey s hs, h _ javascriptcore s hs,
    h _ test262 s hs]

/-- spec 005 FR13: an answer that is a strict function, or what is no function, is not allowed. -/
theorem strict_functions_are_refused : isAllowed [strict] (some 0) = false ∧ isAllowed [.eval, sloppy] (some 0) = false ∧ isAllowed [.eval, sloppy] (some 1) = true := by decide

/-! ## The names of the functions -/

/-- spec 012 FR8: V8's search passes all of Temporal and Intl but for the formatting of lists, and `startsWith` compares whole names. -/
theorem later_texts_of_v8 :
    [n%"%Temporal.Now.instant%", n%"%get Temporal.Duration.prototype.days%", n%"%Intl.NumberFormat%", n%"%Number format function%"].all Callers.isLaterInV8 = true ∧
    [n%"%Intl.ListFormat.prototype.format%", n%"%Array.prototype.map%", n%"%Temporal", n%"%"].all (!Callers.isLaterInV8 ·) = true := by decide +kernel

end EcmaEngine.CallerTest
