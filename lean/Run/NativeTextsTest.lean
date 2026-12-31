import EcmaEngine.CreatedTest
import Run.Later

/-!
# The source text of the functions that are built in

What `Function.prototype.toString` gives for each function of a realm, with each profile (§20.2.3.5): the kernel makes the function as a new realm does, and asks for its text. The
parser of the runner's program says whether the name can stand in it. What programs see is in `tests/profiles/text-of-an-accessor.js` and the cases beside it.
-/

namespace Run.NativeTextsTest

open Ecma EcmaEngine EcmaEngine.FunctionsTest EcmaEngine.BuiltinFunctionTest
open Ecma.Notation (FunctionObject)

/-- The functions of the realm of ES2026 with all texts that came after it, with their places. -/
def all : List (Name × Place × FunctionObject) := functions Ecma.Gen.Es2026.AnnexB.Next.Later.program

/-- The getters and setters among them. -/
def accessors : List (Name × Place × FunctionObject) := all.filter fun (_, p, _) => match p with | .value _ => false | _ => true

/-- An environment with the runner's parser, which is all of a program that these texts need. -/
def env (p : Profile) : Machine.Env (model p) :=
  { prog := { parser := EcmaParse.Es2026.AnnexB.Next.Later.edition.ops }, callers := [], context := [], agent := 0 }

/-- The text of a function that a new realm has, with a profile: its code units, or none where the run stops. -/
def textOf (p : Profile) (f : FunctionObject) : Option (List Nat) :=
  let M := model p
  match Machine.Realm.newFunction (env p) 0 .null true f M.empty with
  | (o, σ) => match Machine.Prim.nativeFunctionSource (env p) [.obj o] σ with
    | .ok (.str s) _ => some (M.strUnits s)
    | _ => none

/-- Whether a name can stand in the text, for the profile of test262. -/
def canStand (name : Utf16) : Option Bool := (Machine.Prim.isNativeName (env .test262) name.units).toOption

/-- spec 012 FR8 (§20.2.3.5): what can stand in the text of a |NativeFunction| as its name, by the parser: a |PropertyName|, also `get` alone, a word that is reserved, a number, a
string and a computed name, with `get` or `set` in front or without; and no other text. -/
theorem names_that_can_stand_there :
    [u%"map", u%"get", u%"get get", u%"get size", u%"set size", u%"delete", u%"$_", u%"get $1", u%"1", u%"'$&'", u%"[Symbol.iterator]", u%"get [Symbol.species]"].all
      (canStand · == some true) = true ∧
    [u%"$&", u%"get $&", u%"a b", u%"get a b", u%"bound f", u%"", u%"get ", u%"#p", u%"-1", u%"a()"].all (canStand · == some false) = true := by
  decide +kernel

/-- Whether a name is a word of ASCII's letters and digits, `$` and `_`, with no digit in front, or two of them behind each other with a space: an |IdentifierName| (§12.7), which can always
stand there. The kernel parses the other names only, for each takes it a while. -/
def isWord (name : Utf16) : Bool :=
  let isLetter (u : Nat) : Bool := Nat.ble 0x61 u && Nat.ble u 0x7A || Nat.ble 0x41 u && Nat.ble u 0x5A || Nat.beq u 0x24 || Nat.beq u 0x5F
  match Machine.Prim.withoutPrefix name.units with
  | [] => false
  | u :: us => isLetter u && us.all fun u => isLetter u || Nat.ble 0x30 u && Nat.ble u 0x39

/-- The functions whose name is no such word, and that have one. -/
def odd : List (Name × Place × FunctionObject) := all.filter fun (_, _, f) => f.name != u%"" && !isWord f.name

/-- spec 012 FR8, spec 002 FR1 (§20.2.3.5): "The representation must have the syntax of a |NativeFunction|", so with the profile of test262 four getters of `RegExp`, and the two for the
`$*` that only JavaScriptCore has, have no name in their text: theirs is no |PropertyName|. Of the other functions each has its name there: a word, or the name of a symbol. -/
theorem odd_names :
    ((odd.filter fun (_, _, f) => textOf .test262 f == some (Profile.test262.nativeTexts.text f.alg [])).map (·.2.2.name)) =
      [u%"get $*", u%"set $*", u%"get $&", u%"get $+", u%"get $`", u%"get $'"] ∧
    ((odd.filter fun (_, _, f) => textOf .test262 f == some (Profile.test262.nativeTexts.text f.alg f.name.units)).map (·.2.2.name)).length + 6 = odd.length := by
  decide +kernel

/-- How many getters and setters have a text that says what they are. -/
def saying (p : Profile) : Nat := (accessors.filter fun (_, _, f) => textOf p f == some (p.nativeTexts.text f.alg f.name.units)).length

/-- spec 012 FR8 (§10.2.9): of the getters and setters V8's all say in their text that they are one, in SpiderMonkey none does, and in JavaScriptCore 37 of them. -/
theorem accessors_by_engine : saying .v8 = accessors.length ∧ saying .spidermonkey = 0 ∧ saying .javascriptcore = 37 := by
  decide +kernel

/-- spec 012 FR8, spec 005 FR13: each name in the lists of `NativeTexts` and `Callers`, and in the limits of the profiles, is that of an algorithm of the runner's program, so none is
there in vain. In ES2026 the function for an element of `Promise.all` is one of PerformPromiseAll, and that name is none here: Deferred Imports Evaluation has an operation for it. -/
theorem lists_name_what_is_there :
    let P := lower Ecma.Gen.Es2026.AnnexB.Next.Later.program (env .test262).prog.parser
    (NativeTexts.withPrefixInJavaScriptCore ++ NativeTexts.withoutSpaceInSpiderMonkey ++ Callers.pastInV8 ++ Callers.seenInV8 ++ Callers.pastInJavaScriptCore ++
        [Callers.defaultConstructor] ++ Profile.all.flatMap fun (_, p) => p.limits.errors.flatMap (·.inside)).all (fun x => (P.def? x).isSome) = true ∧
      (P.def? n%"PerformPromiseAll#01").isNone = true := by
  decide +kernel

/-- spec 012 FR8 (§10.2.9, §18): a name of a table begins with "get " or "set " exactly where the function is a getter or a setter, so what `withoutPrefix` takes away is the prefix. -/
theorem prefixes_are_those_of_accessors :
    (all.all fun (_, p, f) => Machine.Prim.withoutPrefix f.name.units == (nameAndPrefix p f).1.units) = true := by
  decide +kernel

end Run.NativeTextsTest
