import Ecma.Gen.Es2026.AnnexB.Program
import EcmaEngine.Everywhere

/-!
# What headers say that an algorithm takes and returns

A header gives the types of an algorithm's parameters and of what it returns (§5.2.2). Some sentences of the text say something about all headers of a
kind: that internal methods and functions return "either a normal completion or a throw completion" (§6.1.7.2, §6.2.4), what the normal return type
of each essential internal method is (§6.1.7.3), and that conversions take any value of the language (§7.1). The kernel looks at all of them.
-/

namespace EcmaEngine.HeaderTest

open Ecma Ecma.Notation Everywhere

/-- What a type says about completions: the types of the values in normal ones, and whether there are any but normal and throw completions, or
values that are in none. -/
structure Returned where
  normal : List Ty
  isOnlyNormalOrThrow : Bool

/-- The parts of a type: "either _a_ or _b_". -/
def parts : Ty → List Ty
  | .either ts => all ts
  | t => [t]
where
  all : List Ty → List Ty
    | [] => []
    | t :: ts => parts t ++ all ts

/-- What a header says that its algorithm returns. -/
def returned (a : Alg) : Returned := {
  normal := (parts a.returns).flatMap fun | .completion .normal t => parts t | _ => []
  isOnlyNormalOrThrow := (parts a.returns).all fun | .completion .normal _ | .completion .throw_ _ => true | _ => false }

/-! ## Functions and internal methods -/

/-- Whether an algorithm is the behaviour of a built-in function, or an internal method of an object. -/
def isFunctionOrMethod (a : Alg) : Bool := match a.kind with
  | .builtinFunction | .builtinConstructor | .internalMethod _ _ => true
  | .operation | .method _ _ => false

def programs : List Notation.Program := [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program]

/-- The algorithms of the functions and internal methods of a program. -/
def functionsAndMethods (P : Notation.Program) : List Alg := (P.algs.toList.map (·.2)).filter isFunctionOrMethod

/-- "Callable objects that are defined in this specification only return a normal completion or a throw completion", and so do internal methods, as
their headers say. A built-in function has none, and any language value for its result (§10.3). -/
theorem headers : programs.all (fun P => (functionsAndMethods P).all fun a => a.completion && match a.kind with
    | .internalMethod _ _ => (returned a).isOnlyNormalOrThrow
    | _ => match a.returns with | .any => true | _ => (returned a).isOnlyNormalOrThrow) = true := by decide +kernel

mutual
/-- The Completion Records of other kinds that some steps return themselves, those of the closures in them apart. -/
def others : List Step → List Name
  | [] => []
  | s :: ss => ofStep s ++ others ss
def ofStep : Step → List Name
  | .return_ _ e => ofExpr e
  | .if_ _ _ yes no => others yes ++ others no
  | .while_ _ _ body | .until_ _ _ body | .repeat_ _ body | .forEach _ _ _ body => others body
  | _ => []
where
  ofExpr : Expr → List Name
    | .call n%"ReturnCompletion" _ => [n%"return"]
    | .record n%"Completion Record" fs vs => ((fs.zip vs).filterMap fun
      | (n%"Type", .lit (.enum t)) => if [n%"normal", n%"throw"].contains t then none else some t
      | _ => none)
    | _ => []
end

/-- spec 010 FR12 (§6.1.7.2, §6.1.7.3, §6.2.4): "An internal method implicitly returns a Completion Record, either a normal completion that wraps a value of the
return type shown in its invocation pattern, or a throw completion", and "Callable objects that are defined in this specification only return a normal
completion or a throw completion": so say their headers, and no step of one makes a Completion Record of another kind and returns it. -/
theorem completions_of_functions : programs.all (fun P => (functionsAndMethods P).all fun a => a.completion && match a.kind with
    | .internalMethod _ _ => (returned a).isOnlyNormalOrThrow
    | _ => match a.returns with | .any => true | _ => (returned a).isOnlyNormalOrThrow) = true ∧
    programs.all (fun P => (functionsAndMethods P).all fun a => (others (stepsOf a)).isEmpty) = true := ⟨headers, by decide +kernel⟩

/-! ## The normal return types -/

/-- Whether a value of the type `t` is what an internal method is to return: "The normal return type is …" (§6.1.7.3). -/
def isNormalReturn (m : Name) : Ty → Bool
  | .object => [n%"GetPrototypeOf", n%"Construct", n%"Get", n%"Call"].contains m
  | .null => [n%"GetPrototypeOf", n%"Get", n%"Call"].contains m
  | .undefined => [n%"GetOwnProperty", n%"Get", n%"Call"].contains m
  | .record k => Nat.beq m n%"GetOwnProperty" && Nat.beq k n%"Property Descriptor"
  | .boolean | .lit (.bool _) => [n%"SetPrototypeOf", n%"IsExtensible", n%"PreventExtensions", n%"DefineOwnProperty", n%"HasProperty", n%"Set",
      n%"Delete"].contains m
  | .kind .languageValue => [n%"Get", n%"Call"].contains m
  | .listOf (.kind .propertyKey) => Nat.beq m n%"OwnPropertyKeys"
  | _ => false

/-- spec 010 FR12 (§6.1.7.3): "The normal return type is either Object or Null" for [[GetPrototypeOf]], "either Property Descriptor or Undefined" for
[[GetOwnProperty]], "any ECMAScript language type" for [[Get]] and [[Call]], "List" for [[OwnPropertyKeys]], "Object" for [[Construct]], and Boolean for the
others: so say the headers for every kind of object, and those of [[OwnPropertyKeys]] that the List is one of property keys. -/
theorem normal_return_types : programs.all (fun P => P.objects.toList.all fun (_, ms) => ms.all fun (m, id) => match P.algs.find? id with
    | some a => !(returned a).normal.isEmpty && (returned a).normal.all (isNormalReturn m)
    | none => false) = true := by decide +kernel

/-! ## Conversions -/

/-- The operations of §7.1 that convert a value to another type. -/
def conversions : List Name := [n%"ToPrimitive", n%"ToBoolean", n%"ToNumeric", n%"ToNumber", n%"ToIntegerOrInfinity", n%"ToInt32", n%"ToUint32", n%"ToInt16",
  n%"ToUint16", n%"ToInt8", n%"ToUint8", n%"ToUint8Clamp", n%"ToBigInt", n%"ToBigInt64", n%"ToBigUint64", n%"ToString", n%"ToObject", n%"ToPropertyKey",
  n%"ToLength", n%"ToIndex"]

/-- spec 010 FR12 (§7.1): "The conversion abstract operations are polymorphic; they can accept a value of any ECMAScript language type. But no other
specification types are used with these operations": the first parameter of each is "an ECMAScript language value". -/
theorem conversions_take_language_values : programs.all (fun P => conversions.all fun id => match P.algs.find? id with
    | some a => match a.params with
      | p :: _ => match p.type with
        | .kind .languageValue => true
        | _ => false
      | [] => false
    | none => false) = true := by decide +kernel

/-! ## Wrong data -/

/-! ## Dates (§21.4.1) -/

/-- Whether the first step of an algorithm returns *NaN* when one of its parameters is *NaN*: "If _hour_ is not finite, _min_ is not finite, … return *NaN*", for each of them. -/
def givesNaNForNaN (a : Alg) : Bool := match a.body with
  | .steps (.if_ _ c [.return_ _ (.lit (.number .nan))] [] :: _) =>
    let asked : Cond → List Name
      | .not (.pred .isFinite [.var x]) | .is (.var x) (.lit (.number .nan)) => [x]
      | .or cs => cs.flatMap fun | .not (.pred .isFinite [.var x]) => [x] | _ => []
      | _ => []
    a.params.all fun p => (asked c).contains p.name
  | _ => false

/-- The abstract operations that §21.4.1 defines on time values, and on the numbers that they are made of. -/
def onTimeValues : List Name := [n%"Day", n%"TimeWithinDay", n%"DaysInYear", n%"DayFromYear", n%"TimeFromYear", n%"YearFromTime", n%"DayWithinYear", n%"InLeapYear", n%"MonthFromTime",
  n%"DateFromTime", n%"WeekDay", n%"HourFromTime", n%"MinFromTime", n%"SecFromTime", n%"msFromTime", n%"LocalTime", n%"UTC", n%"MakeTime", n%"MakeDay", n%"MakeDate", n%"MakeFullYear", n%"TimeClip"]

/-- spec 010 FR12 (§21.4.1): "in every case, if any argument to one of these functions is *NaN*, the result will be *NaN*". Each of them returns *NaN* for it in its first step, or takes a finite
time value or an integral Number, and so no *NaN*, by its header. (What the notation keeps of "a finite time value" is that it is an integral Number.) -/
theorem date_operations_keep_nan : programs.all (fun P => onTimeValues.all fun f => match P.algs.find? f with
    | some a => !a.params.isEmpty && (givesNaNForNaN a || a.params.all fun p => match p.type with | .kind .integralNumber => true | _ => false)
    | none => false) = true := by decide +kernel

/-- spec 010 FR12, spec 005 FR13 (§6.1.7.3, §6.2.4): `returned` refuses a return completion and a value that is in no completion; `others` finds a completion of another kind that is
returned after a loop or in one branch; and `isNormalReturn` refuses the return type of another method. -/
theorem other_headers_are_refused :
    let says (t : Ty) : Returned := returned { id := n%"A", clause := n%"test", returns := t, body := .steps [] }
    let wrong : Step := .return_ 2 (.call n%"ReturnCompletion" [.lit .undefined])
    let throwing : Ty := .completion .throw_ .any
    (says (.either [.completion .normal .object, throwing])).isOnlyNormalOrThrow = true ∧ (says (.either [.completion .return_ .object, throwing])).isOnlyNormalOrThrow = false ∧
      (says (.either [.object, throwing])).isOnlyNormalOrThrow = false ∧ (says throwing).normal.isEmpty = true ∧
      others [.repeat_ 1 [], .if_ 3 (.is (.lit .null) (.lit .null)) [] [wrong]] = [n%"return"] ∧
      others [.return_ 1 (.record n%"Completion Record" [n%"Type", n%"Value"] [.lit (.enum n%"break"), .lit .undefined])] = [n%"break"] ∧
      others [.return_ 1 (.record n%"Completion Record" [n%"Type", n%"Value"] [.lit (.enum n%"throw"), .lit .undefined])] = [] ∧
      isNormalReturn n%"GetPrototypeOf" .null = true ∧ isNormalReturn n%"Construct" .null = false ∧ isNormalReturn n%"HasProperty" .undefined = false ∧
      isNormalReturn n%"OwnPropertyKeys" (.listOf (.kind .languageValue)) = false := by decide +kernel

end EcmaEngine.HeaderTest
