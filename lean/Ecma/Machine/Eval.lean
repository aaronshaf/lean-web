import Ecma.Machine.Locals
import Ecma.Machine.Prim

/-!
# Evaluating expressions and conditions

The meaning of the notation's expressions and conditions, without their calls (spec 011 FR2). Both are
functions by structural recursion that thread the store, since an expression can create Lists and
Records. Arguments are evaluated from left to right (§5.2, Evaluation Order).
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-- "The word “is” is used to compare two values for equality" (§5.2.7): the same value, by identity for
values with identity and by content for the others. -/
def isSame : Value M → Value M → Bool
  | .undefined, .undefined => true
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .str a, .str b => M.strIs a b
  | .sym a, .sym b => Nat.beq a b
  | .num a, .num b => M.numIs a b
  | .big a, .big b => M.bigIs a b
  | .obj a, .obj b => Nat.beq a b
  | .math a, .math b => Math.same a b
  | .enum a, .enum b => Nat.beq a b
  | .list a, .list b => Nat.beq a b
  | .record a, .record b => Nat.beq a b
  | .alg a, .alg b => Nat.beq a b
  | .node t n, .node t' n' => Nat.beq t t' && Nat.beq n.id n'.id
  | .text a, .text b => M.strIs a b
  | .prop o (.str a), .prop o' (.str b) => Nat.beq o o' && M.strIs a b
  | .prop o (.sym a), .prop o' (.sym b) => Nat.beq o o' && Nat.beq a b
  | _, _ => false

/-- Whether a value is among some values. -/
def isAmong (v : Value M) : List (Value M) → Bool
  | [] => false
  | w :: ws => match isSame v w with
    | true => true
    | false => isAmong v ws

/-- Whether two of the values are the same. -/
def hasDuplicates : List (Value M) → Bool
  | [] => false
  | v :: vs => match isAmong v vs with
    | true => true
    | false => hasDuplicates vs

/-! ## Literals -/

/-- The rational number `num / den`. -/
def ratio (num : Int) (den : Nat) : Math :=
  match den with
  | 1 => .int num
  | _ => .ofRat (mkRat num den)

/-- The UTF-16 encoding of code points (§11.1.1). -/
def encode : List Nat → List Nat
  | [] => []
  | cp :: cps => match Nat.ble cp 0xFFFF with
    | true => cp :: encode cps
    | false => (Nat.div (cp - 0x10000) 0x400 + 0xD800) ::
        (Nat.mod (cp - 0x10000) 0x400 + 0xDC00) :: encode cps

/-- The value a literal denotes. -/
def literal (E : Env M) (σ : M.Store) : Lit → Except Fault (Value M)
  | .undefined => .ok .undefined
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .string s => .ok (.str (M.strLit s))
  | .number .nan => .ok (.num M.numNaN)
  | .number (.infinity false) => .ok (.num (M.numOf .posInf))
  | .number (.infinity true) => .ok (.num (M.numOf .negInf))
  | .number .negativeZero => .ok (.num M.numNegZero)
  | .number (.rational n d) => .ok (.num (M.numOf (ratio n d)))
  | .bigint n => .ok (.big (M.bigOf n))
  | .math n d => .ok (.math (ratio n d))
  | .infinity false => .ok (.math .posInf)
  | .infinity true => .ok (.math .negInf)
  | .enum x => .ok (.enum x)
  | .intrinsic x => match Prim.intrinsic E x σ with
    | some v => .ok v
    | none => .error (.unsupported x)
  | .symbol x => match M.field σ E.agent x with
    | .absent => .error (.unsupported x)
    | v => .ok v
  | .codeUnit u => .ok (Prim.nat u)
  | .codePoint u => .ok (Prim.nat u)
  | .text cps => .ok (.text (M.strOfUnits (encode cps)))
  | .nonterminal x => .ok (.enum x)
  -- Not implemented yet: a goal symbol with its grammatical parameters.
  | .goal x _ => .error (.unsupported x)
  | .terminal cps => .ok (.text (M.strOfUnits (encode cps)))
  | .algorithm id => .ok (.alg id)
  | .field x => .ok (.enum x)

/-! ## What a value is -/

/-- Whether the schema `k` is `schema` or a subclass of it (§9.1). `fuel` bounds the depth of the
hierarchy. -/
def isSubschema (E : Env M) (schema : Name) : (fuel : Nat) → (k : Name) → Bool
  | 0, _ => false
  | fuel + 1, k => match Nat.beq k schema with
    | true => true
    | false => match E.prog.schemas.find? k with
      | some { parent := some p, .. } => isSubschema E schema fuel p
      | _ => false

/-- Whether a value is a Record of a schema. -/
def isRecordOf (E : Env M) (σ : M.Store) (schema : Name) : Value M → Bool
  | .record r => match M.kind σ r with
    | some k => match Nat.beq schema n%"Record" with
      | true => true
      | false => isSubschema E schema 8 k
    | none => false
  | .completion .. => match Nat.beq schema n%"Record" with
    | true => true
    | false => Nat.beq schema n%"Completion Record"
  | _ => false

/-- Whether a field, internal slot or internal method is there. -/
def isThere : Value M → Bool
  | .absent => false
  | _ => true

/-- Whether an object has an internal slot. -/
def hasSlot (σ : M.Store) (f : Name) : Value M → Bool
  | .obj r => isThere (M.field σ r f)
  | _ => false

/-- The definition of an internal method of an object: its own, or that of ordinary objects
(§6.1.7.2). -/
def internalMethodOf (E : Env M) (σ : M.Store) (r : Ref) (m : Name) : Value M :=
  match M.field σ r m with
  | .absent => Prim.methodOf E n%"ordinary object" m
  | v => v

/-- Whether an object has an internal method. -/
def hasInternalMethod (E : Env M) (σ : M.Store) (m : Name) : Value M → Bool
  | .obj r => isThere (internalMethodOf E σ r m)
  | _ => false

/-- Whether none of the essential internal methods of an object is its own: it is an ordinary object
(§6.1.7.2). -/
def isOrdinary (E : Env M) (σ : M.Store) (r : Ref) : Bool :=
  match E.prog.objects.find? n%"ordinary object" with
  | some ms => ms.all fun (m, _) => !isThere (M.field σ r m)
  | none => false

/-- Whether an object has an internal method as a kind of exotic object defines it. -/
def isExotic (E : Env M) (σ : M.Store) (kind m : Name) : Value M → Bool
  | .obj r => match M.field σ r m, Prim.methodOf E kind m with
    | .alg a, .alg b => Nat.beq a b
    | _, _ => false
  | _ => false

/-- Whether an object's [[Extensible]] internal slot is *true*. -/
def isExtensible (σ : M.Store) : Value M → Bool
  | .obj r => match M.field σ r n%"Extensible" with
    | .bool true => true
    | _ => false
  | _ => false

/-- Whether an integer is between two others. -/
def between (lo hi : Nat) : Value M → Bool
  | .math (.int (.ofNat n)) => Nat.ble lo n && Nat.ble n hi
  | _ => false

/-- Whether a value is of a kind. -/
def isKind (E : Env M) (σ : M.Store) (v : Value M) : Kind → Bool
  | .languageValue => v.isLanguageValue
  | .propertyKey => match v with
    | .str _ | .sym _ => true
    | _ => false
  | .arrayIndex => match v with
    | .str s => (Prim.arrayIndex? s).isSome
    | _ => false
  | .privateName => isRecordOf E σ n%"Private Name" v
  | .mathematicalValue => match v with
    | .math (.int _) | .math (.frac ..) => true
    | _ => false
  | .integer => match v with
    | .math (.int _) => true
    | _ => false
  | .nonNegativeInteger => match v with
    | .math (.int (.ofNat _)) => true
    | _ => false
  | .positiveInteger => match v with
    | .math (.int (.ofNat (_ + 1))) => true
    | _ => false
  | .integralNumber => match v with
    | .num x => (Prim.intOfNum x).isSome
    | _ => false
  | .nonNegativeIntegralNumber => match v with
    | .num x => match Prim.intOfNum x with
      | some (.ofNat _) => true
      | _ => false
    | _ => false
  | .nonNegativeFiniteNumber => match v with
    | .num x => match M.numMath x with
      | some x => !x.lt (.int 0)
      | none => false
    | _ => false
  | .closure | .jobClosure => match v with
    | .closure .. => true
    | _ => false
  | .executionContext => isRecordOf E σ n%"execution context" v
  | .dataBlock => isRecordOf E σ n%"Data Block" v
  | .sharedDataBlock => isRecordOf E σ n%"Shared Data Block" v
  | .byte => between 0 255 v
  | .list => match v with
    | .list _ => true
    | _ => false
  | .record => match v with
    | .record _ | .completion .. => true
    | _ => false
  | .parseNode => match v with
    | .node .. => true
    | _ => false
  | .nonterminalInstance => match v with
    | .node _ (.node ..) => true
    | _ => false
  | .grammarSymbol => match v with
    | .enum _ | .text _ => true
    | _ => false
  | .nonterminal | .fieldName => match v with
    | .enum _ => true
    | _ => false
  | .codeUnit => between 0 0xFFFF v
  | .leadingSurrogate => between 0xD800 0xDBFF v
  | .trailingSurrogate => between 0xDC00 0xDFFF v
  | .codePoint => between 0 0x10FFFF v
  | .sourceText => match v with
    | .text _ | .list _ => true
    | _ => false
  | .algorithmSteps => match v with
    | .alg _ => true
    | _ => false
  | .agentSignifier => match v with
    | .enum _ | .record _ => true
    | _ => false
  | .functionObject => hasInternalMethod E σ n%"Call" v
  | .constructor => hasInternalMethod E σ n%"Construct" v
  | .ecmaScriptFunction => hasSlot σ n%"ECMAScriptCode" v
  | .builtinFunction => hasSlot σ n%"Behaviour" v
  | .boundFunction => hasSlot σ n%"BoundTargetFunction" v
  | .ordinaryObject => match v with
    | .obj r => isOrdinary E σ r
    | _ => false
  | .extensibleObject => isExtensible σ v
  | .ordinaryExtensibleObject => match v with
    | .obj r => isOrdinary E σ r && isExtensible σ v
    | _ => false
  | .immutablePrototype =>
    isExotic E σ n%"immutable prototype exotic object" n%"SetPrototypeOf" v
  | .array => isExotic E σ n%"Array exotic object" n%"DefineOwnProperty" v
  | .stringExotic => isExotic E σ n%"String exotic object" n%"GetOwnProperty" v
  | .argumentsExotic => isExotic E σ n%"arguments exotic object" n%"GetOwnProperty" v
  | .typedArray => hasSlot σ n%"TypedArrayName" v
  | .moduleNamespace => isExotic E σ n%"module namespace exotic object" n%"GetOwnProperty" v
  | .proxy => hasSlot σ n%"ProxyHandler" v
  | .promise => hasSlot σ n%"PromiseState" v
  | .generator => hasSlot σ n%"GeneratorState" v
  | .asyncGenerator => hasSlot σ n%"AsyncGeneratorState" v
  | .iteratorResult => match v with
    | .obj _ => true
    | _ => false
  | .finalizationRegistry => hasSlot σ n%"CleanupCallback" v

/-- Whether a Completion Record's [[Type]] is of a kind (§6.2.4). -/
def isCompletionKind (type : Name) : CompletionKind → Bool
  | .normal => Nat.beq type n%"normal"
  | .break_ => Nat.beq type n%"break"
  | .continue_ => Nat.beq type n%"continue"
  | .return_ => Nat.beq type n%"return"
  | .throw_ => Nat.beq type n%"throw"
  | .abrupt => !Nat.beq type n%"normal"

/-- `a` ≤ `b` for numeric values of one type, where *-0*𝔽 comes before *+0*𝔽: "For the purpose of
defining intervals, *-0*𝔽 < *+0*𝔽" (§5.2.5). -/
def intervalLe : Value M → Value M → Bool
  | .math a, .math b => a.le b
  | .num a, .num b => match M.numLt a b with
    | true => true
    | false => match M.numIs a b with
      | true => !M.numIs a M.numNaN
      | false => M.numIs a M.numNegZero && M.numIs b (M.numOf (.int 0))
  | .big a, .big b => decide (M.bigInt a ≤ M.bigInt b)
  | _, _ => false

mutual
/-- "`v` is a T". -/
def isA (E : Env M) (σ : M.Store) : Ty → Value M → Bool
  | .any, _ => true
  | .undefined, v => match v with | .undefined => true | _ => false
  | .null, v => match v with | .null => true | _ => false
  | .boolean, v => match v with | .bool _ => true | _ => false
  | .string, v => match v with | .str _ => true | _ => false
  | .symbol, v => match v with | .sym _ => true | _ => false
  | .number, v => match v with | .num _ => true | _ => false
  | .bigint, v => match v with | .big _ => true | _ => false
  | .object, v => match v with | .obj _ => true | _ => false
  | .kind k, v => isKind E σ v k
  | .lit l, v => match literal E σ l with
    | .ok w => isSame v w
    | .error _ => false
  | .record schema, v => isRecordOf E σ schema v
  | .recordWith fields types, v => match v with
    | .record r => fieldsAre E σ r fields types
    | _ => false
  | .listOf t, v => match v with
    | .list r => (M.elems σ r).all fun w => isA E σ t w
    | _ => false
  | .nonEmptyListOf t, v => match v with
    | .list r => match M.elems σ r with
      | [] => false
      | ws => ws.all fun w => isA E σ t w
    | _ => false
  | .completion k t, v => match v with
    | .completion type w _ => isCompletionKind type k && isA E σ t w
    | _ => false
  | .either ts, v => isAnyOf E σ ts v
  | .butNot t u, v => isA E σ t v && !isA E σ u v
  | .node nt, v => match v with
    | .node _ n => n.isInstance nt
    | _ => false
  | .interval t lo hi, v => isA E σ t v && match literal E σ lo, literal E σ hi with
    | .ok a, .ok b => intervalLe a v && intervalLe v b
    | _, _ => false
  | .errorObject _, v => hasSlot σ n%"ErrorData" v
  | .withSlot f, v => hasSlot σ f v
/-- Whether a value is of one of the types. -/
def isAnyOf (E : Env M) (σ : M.Store) : List Ty → Value M → Bool
  | [], _ => false
  | t :: ts, v => match isA E σ t v with
    | true => true
    | false => isAnyOf E σ ts v
/-- Whether a Record has the fields, with values of the types. -/
def fieldsAre (E : Env M) (σ : M.Store) (r : Ref) : List Name → List Ty → Bool
  | f :: fs, t :: ts => match M.field σ r f with
    | .absent => false
    | v => match isA E σ t v with
      | true => fieldsAre E σ r fs ts
      | false => false
  | [], [] => true
  | _, _ => false
end

/-! ## Predicates -/

/-- The arguments are not what the sentence speaks of. -/
def badTest {α : Type} : Except Fault α := .error (.stuck n%"argument types")

/-- What a binding is, for the sentences "the binding for _N_ in _envRec_ is …" (§9.1.1.1). -/
def bindingIs (f : Binding M.toSorts → Bool) (args : List (Value M)) (σ : M.Store) :
    Except Fault Bool :=
  match args with
  | [.str n, .record env] | [.record env, .str n] => match M.binding σ env n with
    | some b => .ok (f b)
    | none => .error (.stuck n%"no such binding")
  | _ => badTest

/-- What a property is, for the sentences "_X_ is a data property". -/
def propertyIs (f : Property M.toSorts → Bool) (args : List (Value M)) (σ : M.Store) :
    Except Fault Bool :=
  match args with
  | [.prop o k] => match Prim.propertyOf σ o k with
    | some p => .ok (f p)
    | none => .error (.stuck n%"no such property")
  | _ => badTest

/-- "`child` is an instance of `symbol`" (§5.1.4): a nonterminal, or a terminal given by its text. -/
def isInstanceOfSymbol (σ : M.Store) (tree : Ref) (n : ParseNode) : Value M → Except Fault Bool
  | .enum nt => .ok (n.isInstance nt)
  | .text s => match n with
    | .term .. => match Prim.textOf σ tree n with
      | some t => .ok (M.strIs t s)
      | none => badTest
    | _ => .ok false
  | _ => badTest

/-- "a fully populated Property Descriptor": "either an accessor descriptor or a data descriptor" that "has
all of the corresponding fields" (§6.2.6). -/
def isFullyPopulated (σ : M.Store) (d : Ref) : Bool :=
  let has := fun f => isThere (M.field σ d f)
  has n%"Enumerable" && has n%"Configurable" &&
    ((has n%"Get" && has n%"Set") || (has n%"Value" && has n%"Writable"))

/-- Whether an own property is configurable. -/
def isConfigurable : Property M.toSorts → Bool
  | .data _ _ _ c | .accessor _ _ _ c => c

/-- Whether each of the own properties with these keys is configurable. -/
def allConfigurable (σ : M.Store) (o : Ref) : List (Key M.toSorts) → Bool
  | [] => true
  | k :: ks => match M.prop σ o k with
    | some p => isConfigurable p && allConfigurable σ o ks
    | none => false

/-- Whether a source text is `use strict` between quotation marks: "either of the exact code point sequences
`"use strict"` or `'use strict'`" (§11.2.1). -/
def isUseStrict (s : M.Str) : Bool :=
  M.strIs s (M.strLit u%"\"use strict\"") || M.strIs s (M.strLit u%"'use strict'")

/-- "the Directive Prologue of" a body "contains a Use Strict Directive" (§11.2.1). -/
def hasUseStrict (σ : M.Store) (tree : Ref) (n : ParseNode) : Except Fault Bool :=
  match M.field σ tree n%"Text" with
  | .text s => .ok ((prologue (bodyItems n)).any fun (a, b) => isUseStrict (M.strSub s a b))
  | _ => badTest

/-- The meaning of each `Ecma.Notation.Pred`: its constructor quotes the sentence. -/
def predicate (E : Env M) (σ : M.Store) : Pred → List (Value M) → Except Fault Bool
  | .isFinite, [.num x] => match M.numView x with
    | .real _ | .negZero => .ok true
    | _ => .ok false
  | .isFinite, [.math x] => .ok x.rat?.isSome
  | .isEven, [.math (.int n)] => .ok (Int.emod n 2 == 0)
  | .isEven, [.num x] => .ok (match Prim.intOfNum x with
    | some n => Int.emod n 2 == 0
    | none => false)
  | .isOdd, [.math (.int n)] => .ok (Int.emod n 2 == 1)
  | .isOdd, [.num x] => .ok (match Prim.intOfNum x with
    | some n => Int.emod n 2 == 1
    | none => false)
  | .isEmpty, [.list r] => .ok (Nat.beq (M.length σ r) 0)
  | .isEmpty, [.text s] => .ok (Nat.beq (M.strLength s) 0)
  | .isEmpty, [.str s] => .ok (Nat.beq (M.strLength s) 0)
  | .hasDuplicates, [.list r] => .ok (hasDuplicates (M.elems σ r))
  | .sameCodeUnits, [.str a, .str b] => .ok (M.strIs a b)
  | .isStrictModeCode, [.node _ n] => .ok n.strict
  | .hasUseStrictDirective, [.node t n] => hasUseStrict σ t n
  | .hasAtMostDigits, [.math x, .math (.int (.ofNat n))] => match x.hasAtMostDigits n with
    | some b => .ok b
    | none => badTest
  | .isInstanceOf, [.node t n, symbol] => isInstanceOfSymbol σ t n symbol
  | .sameNode, [a, b] => .ok (isSame a b)
  | .hasOwnProperty, [.obj o, k] => match k.key? with
    | some k => .ok (M.prop σ o k).isSome
    | none => badTest
  | .isDataProperty, args => propertyIs (fun | .data .. => true | _ => false) args σ
  | .isAccessorProperty, args => propertyIs (fun | .accessor .. => true | _ => false) args σ
  | .hasSlotNamed, [.obj o, .enum f] => .ok (isThere (M.field σ o f))
  | .isFullyPopulated, [.record d] => .ok (isFullyPopulated σ d)
  | .hasNoFields, [.record d] => .ok (M.fields σ d).isEmpty
  | .hasNoOwnProperties, [.obj o] => .ok (M.propKeys σ o).isEmpty
  | .allConfigurable, [.obj o] => .ok (allConfigurable σ o (M.propKeys σ o))
  | .isIntrinsicName, [.str s] =>
    .ok (Prim.intrinsic E (Prim.nameOfUnits 0 (M.strUnits s)) σ).isSome
  | .isReplaceable, _ => .error (.unsupported n%"Annex B.3.2")
  | .hasBinding, [.record env, .str n] => .ok (M.binding σ env n).isSome
  | .isUninitialized, args => bindingIs (fun | .direct .absent _ _ _ => true | _ => false) args σ
  | .isMutable, args => bindingIs (fun | .direct _ m _ _ => m | _ => false) args σ
  | .isStrictBinding, args => bindingIs (fun | .direct _ _ s _ => s | .indirect .. => true) args σ
  | .isDeletable, args => bindingIs (fun | .direct _ _ _ d => d | _ => false) args σ
  | .isIndirect, args => bindingIs (fun | .indirect .. => true | _ => false) args σ
  | .contextStackEmpty, [] => .ok E.context.isEmpty
  | .isSuspended, [_] => .ok false
  | .hostSupports, _ => .ok M.annexB
  -- No profile is a web browser's yet.
  | .hostIsBrowser, _ => .ok false
  -- "Optionally, set _F_.[[InitialName]] to _name_" (§10.2.9): every profile does.
  | .implementationDecides, _ => .ok true
  -- Not implemented yet, each used by a transcribed clause.
  | .isJsonText, _ => .error (.unsupported n%"isJsonText")
  | .isInTable, _ => .error (.unsupported n%"isInTable")
  | .isReached, _ => .error (.unsupported n%"isReached")
  | .isIntegerIndex, _ => .error (.unsupported n%"isIntegerIndex")
  | .isValidUtf8, _ => .error (.unsupported n%"isValidUtf8")
  | .isForCatchClause, _ => .error (.unsupported n%"isForCatchClause")
  | .productionMatches, _ => .error (.unsupported n%"productionMatches")
  | .hasParameter, _ => .error (.unsupported n%"hasParameter")
  | .isMatchedBy, _ => .error (.unsupported n%"isMatchedBy")
  | .isReservedWord, _ => .error (.unsupported n%"isReservedWord")
  | .hasCodePointsOtherThan, _ => .error (.unsupported n%"hasCodePointsOtherThan")
  | .hasRepeatedCodePoint, _ => .error (.unsupported n%"hasRepeatedCodePoint")
  | .hasDuplicateProto, _ => .error (.unsupported n%"hasDuplicateProto")
  | .isForParseJSON, _ => .error (.unsupported n%"isForParseJSON")
  | .isDirectEval, _ => .error (.unsupported n%"isDirectEval")
  | .isNestedWithin, _ => .error (.unsupported n%"isNestedWithin")
  | .isContainedWithin, _ => .error (.unsupported n%"isContainedWithin")
  | .isBodyOf, _ => .error (.unsupported n%"isBodyOf")
  | .duplicatesAreFunctions, _ => .error (.unsupported n%"duplicatesAreFunctions")
  | .isDeleteError, _ => .error (.unsupported n%"isDeleteError")
  | .hasPrivateNameConflict, _ => .error (.unsupported n%"hasPrivateNameConflict")
  | .hasSlotsOf, _ => .error (.unsupported n%"hasSlotsOf")
  | _, _ => badTest

/-- "`a` < `b`" and the like, "as determined by the type of the operands" (§5.2.5). On Numbers they are
the comparisons of IEEE 754-2019: false when an operand is *NaN* (but ≠), and *+0*𝔽 = *-0*𝔽. -/
def compareValues (op : Compare) : Value M → Value M → Except Fault Bool
  | .math a, .math b => .ok <| match op with
    | .lt => a.lt b
    | .le => a.le b
    | .gt => b.lt a
    | .ge => b.le a
    | .eq => Math.same a b
    | .ne => !Math.same a b
  | .num a, .num b =>
    let nan := M.numIs a M.numNaN || M.numIs b M.numNaN
    let lt := M.numLt a b
    let gt := M.numLt b a
    .ok <| match op with
    | .lt => lt
    | .le => !nan && !gt
    | .gt => gt
    | .ge => !nan && !lt
    | .eq => !nan && !lt && !gt
    | .ne => nan || lt || gt
  | .big a, .big b =>
    let a := M.bigInt a
    let b := M.bigInt b
    .ok <| match op with
    | .lt => decide (a < b)
    | .le => decide (a ≤ b)
    | .gt => decide (b < a)
    | .ge => decide (b ≤ a)
    | .eq => decide (a = b)
    | .ne => !decide (a = b)
  | _, _ => badTest

/-- Whether the symbols of a right-hand side are there or not, as a rule or a pattern asks: `(i, b)` for
the symbol at position `i`. -/
def presentAs (kids : List ParseNode) : List (Nat × Bool) → Bool
  | [] => true
  | (i, b) :: rest => match (kids.getD i .absent).present == b with
    | true => presentAs kids rest
    | false => false

/-- Whether a Parse Node matches one of the alternatives. -/
def matchesAlt (n : ParseNode) : List AltPattern → Bool
  | [] => false
  | a :: as => match Nat.beq n.alt a.alt with
    | true => match presentAs n.kids a.optionals with
      | true => true
      | false => matchesAlt n as
    | false => matchesAlt n as

/-! ## Expressions

A function that goes on with the result of an evaluation is a definition of its own, because the kernel
copies the body of a function each time it unfolds it (spec 011 FR14). -/

/-- The locals of an algorithm. -/
abbrev Locals (M : Model) := Array (Value M)

/-- The values of the captured locals. -/
def capture (L : Locals M) : List Nat → List (Value M)
  | [] => []
  | i :: is => local? L i :: capture L is

/-- The value of a local that has to have one. -/
def readLocal (v : Value M) (σ : M.Store) : Res M (Value M) :=
  match v with
  | .absent => .fail (.stuck n%"no value") σ
  | v => .ok v σ

/-- The value of a literal. -/
def readLiteral (v : Except Fault (Value M)) (σ : M.Store) : Res M (Value M) :=
  match v with
  | .ok v => .ok v σ
  | .error why => .fail why σ

/-- « `vs` » -/
def makeList : Res M (List (Value M)) → Res M (Value M)
  | .ok vs σ => Prim.newList vs σ
  | .fail why σ => .fail why σ

/-- A field of a Completion Record (§6.2.4). -/
def completionField (f : Name) (t : Name) (v w : Value M) (σ : M.Store) : Res M (Value M) :=
  match Nat.beq f n%"Value" with
  | true => .ok v σ
  | false => match Nat.beq f n%"Type" with
    | true => .ok (.enum t) σ
    | false => match Nat.beq f n%"Target" with
      | true => .ok w σ
      | false => .fail (.stuck f) σ

/-- `v.[[f]]`: a field of a Record, an internal slot of an object, or the [[Description]] of a
Symbol. -/
def getField (f : Name) : Res M (Value M) → Res M (Value M)
  | .ok (.record r) σ => Prim.fieldOf σ r f
  | .ok (.obj r) σ => Prim.fieldOf σ r f
  | .ok (.sym r) σ => Prim.fieldOf σ r f
  | .ok (.completion t v w) σ => completionField f t v w σ
  | .ok _ σ => .fail (.stuck f) σ
  | .fail why σ => .fail why σ

/-- The Completion Record with these fields. No algorithm puts one inside another. -/
def makeCompletion (fields : List (Name × Value M)) (σ : M.Store) : Res M (Value M) :=
  match find? n%"Type" fields, find? n%"Value" fields, find? n%"Target" fields with
  | some (.enum _), some (.completion ..), _ => .fail (.stuck n%"nested Completion Record") σ
  | some (.enum t), some v, some w => .ok (.completion t v w) σ
  | _, _, _ => .fail (.stuck n%"Completion Record") σ

/-- A new Record (§6.2.2). A Completion Record is a value; every other Record is in the store. -/
def makeRecord (schema : Name) (fields : List Name) : Res M (List (Value M)) → Res M (Value M)
  | .ok vs σ => match Nat.beq schema n%"Completion Record" with
    | true => makeCompletion (fields.zip vs) σ
    | false => match M.alloc σ schema (fields.zip vs) with
      | (r, σ) => .ok (.record r) σ
  | .fail why σ => .fail why σ

/-- `r[i]`, for the List at `r`. -/
def elementAt (r : Ref) : Res M (Value M) → Res M (Value M)
  | .ok (.math (.int (.ofNat n))) σ => match M.elem σ r n with
    | some v => .ok v σ
    | none => .fail (.stuck n%"List index") σ
  | .ok _ σ => .fail (.stuck n%"List index") σ
  | .fail why σ => .fail why σ

/-- `e[i]` (§6.2.2), when `e` is evaluated and `i` is not. -/
def getElement (i : M.Store → Res M (Value M)) : Res M (Value M) → Res M (Value M)
  | .ok (.list r) σ => elementAt r (i σ)
  | .ok _ σ => .fail (.stuck n%"not a List") σ
  | .fail why σ => .fail why σ

/-- The value of a primitive, when its arguments are evaluated. -/
def runPrim (p : Notation.Prim) (E : Env M) : Res M (List (Value M)) → Res M (Value M)
  | .ok vs σ => Prim.run p E vs σ
  | .fail why σ => .fail why σ

/-- The elements a "For each" step goes over. -/
def elementsOf : Res M (Value M) → Res M (Value M)
  | .ok (.list r) σ => .ok (.rest (M.elems σ r)) σ
  | .ok _ σ => .fail (.stuck n%"not a List") σ
  | .fail why σ => .fail why σ

/-- A value as a Completion Record. -/
def toCompletion : Res M (Value M) → Res M (Value M)
  | .ok (.completion t v w) σ => .ok (.completion t v w) σ
  | .ok v σ => .ok (.normal v) σ
  | .fail why σ => .fail why σ

/-- The children a rule refers to, as arguments. -/
def kidArgs (tree : Ref) (kids : List ParseNode) : List Nat → List (Value M)
  | [] => []
  | i :: is => (match nth .absent kids i with
    | .absent => .absent
    | k => .node tree k) :: kidArgs tree kids is

/-- The Parse Node of a source text (§11.1.6), or ~syntax-error~. The text becomes a Record of its own, whose
address tells the nodes of one parse from those of another: "Parse Nodes are … unique to a parse"
(§5.1.4). -/
def parseText (E : Env M) (text : M.Str) (goal : Name) (σ : M.Store) : Res M (Value M) :=
  match E.prog.parser.parse goal 0 false (M.strUnits text) with
  | .ok root => match M.alloc σ n%"Source Text" [(n%"Text", .text text)] with
    | (tree, σ) => .ok (.node tree root) (M.setField σ tree n%"Root" (.node tree root))
  | .error (.syntaxError _) => .ok (.enum n%"syntax-error") σ
  | .error (.unsupported what) => .fail (.unsupported what) σ
  | .error .limit => .fail (.limit n%"parser") σ

/-- `parseText` for a String, or a sequence of code points, and a goal symbol. -/
def parseValues (E : Env M) : Res M (List (Value M)) → Res M (Value M)
  | .ok [.text s, .enum goal] σ => parseText E s goal σ
  | .ok [.str s, .enum goal] σ => parseText E s goal σ
  | .ok [v, .enum goal] σ => match Prim.codePointsVal σ v with
    | some cps => parseText E (M.strOfUnits (encode cps)) goal σ
    | none => .fail (.stuck n%"source text") σ
  | .ok _ σ => .fail (.stuck n%"source text") σ
  | .fail why σ => .fail why σ

/-- The rules among `rs` for a node with these children, as Abstract Closures over the node and the children
they refer to. -/
def closuresFor (tree : Ref) (n : ParseNode) : List Rule → List (Value M)
  | [] => []
  | r :: rs => match presentAs n.kids r.optionals with
    | true => .closure r.proc (.node tree n :: kidArgs tree n.kids r.kids) :: closuresFor tree n rs
    | false => closuresFor tree n rs

/-- `closuresFor` for every node of a list. -/
def earlyErrorClosures (P : Program) (tree : Ref) : List ParseNode → List (Value M)
  | [] => []
  | n :: ns => match P.earlyErrors.find? n.alt with
    | some rs => closuresFor tree n rs ++ earlyErrorClosures P tree ns
    | none => earlyErrorClosures P tree ns

/-- The early error rules of a parsed text. -/
def earlyErrorsOf (P : Program) : Res M (Value M) → Res M (Value M)
  | .ok (.node tree n) σ => .ok (.rest (earlyErrorClosures P tree (n.earlyErrorNodes []))) σ
  | .ok _ σ => .fail (.stuck n%"not a Parse Node") σ
  | .fail why σ => .fail why σ

/-- `v` in front of the values that come after it. -/
def prependTo (v : Value M) : Res M (List (Value M)) → Res M (List (Value M))
  | .ok vs σ => .ok (v :: vs) σ
  | .fail why σ => .fail why σ

/-- A value in front of the ones that are still to be evaluated. -/
def andThen (rest : M.Store → Res M (List (Value M))) : Res M (Value M) → Res M (List (Value M))
  | .ok v σ => prependTo v (rest σ)
  | .fail why σ => .fail why σ

mutual
/-- The value of an expression, and the store after it. -/
def eval (E : Env M) (L : Locals M) : Exp → M.Store → Res M (Value M)
  | .var i, σ => readLocal (local? L i) σ
  | .lit l, σ => readLiteral (literal E σ l) σ
  | .list items, σ => makeList (evalAll E L items σ)
  | .record schema fields values, σ => makeRecord schema fields (evalAll E L values σ)
  | .field e f, σ => getField f (eval E L e σ)
  | .index e i, σ => getElement (eval E L i) (eval E L e σ)
  | .prim p args, σ => runPrim p E (evalArgs E L args σ)
  | .closure a captures, σ => .ok (.closure a (capture L captures)) σ
  | .elements e, σ => elementsOf (eval E L e σ)
  | .asCompletion e, σ => toCompletion (eval E L e σ)
  | .parse e g, σ => parseValues E (andThen (fun σ => andThen (.ok []) (eval E L g σ)) (eval E L e σ))
  | .earlyErrors e, σ => earlyErrorsOf E.prog (eval E L e σ)
/-- The values of expressions, from left to right. -/
def evalAll (E : Env M) (L : Locals M) : List Exp → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | e :: es, σ => andThen (evalAll E L es) (eval E L e σ)
/-- The values of arguments, from left to right. An optional parameter that is not present can be passed
on, and is then not present there either. -/
def evalArgs (E : Env M) (L : Locals M) : List Exp → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | .var i :: es, σ => prependTo (local? L i) (evalArgs E L es σ)
  | e :: es, σ => andThen (evalArgs E L es) (eval E L e σ)
end

/-! ## Conditions -/

/-- Whether an optional parameter was passed, or an optional symbol matched. -/
def isPresent : Value M → Bool
  | .absent => false
  | .node _ n => n.present
  | _ => true

/-- A truth value and the store, from a predicate. -/
def Res.ofExcept (σ : M.Store) : Except Fault Bool → Res M Bool
  | .ok b => .ok b σ
  | .error why => .fail why σ

/-- What a function of a value and the store says about an evaluated expression. -/
def about (f : Value M → M.Store → Except Fault Bool) : Res M (Value M) → Res M Bool
  | .ok v σ => .ofExcept σ (f v σ)
  | .fail why σ => .fail why σ

/-- What a function of values and the store says about evaluated expressions. -/
def aboutAll (f : List (Value M) → M.Store → Except Fault Bool) : Res M (List (Value M)) → Res M Bool
  | .ok vs σ => .ofExcept σ (f vs σ)
  | .fail why σ => .fail why σ

/-- "`a` is `b`" -/
def areSame (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | [v, w] => .ok (isSame v w)
  | _ => badTest

/-- "`a` is one of" the others. -/
def firstIsAmong (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | v :: ws => .ok (isAmong v ws)
  | _ => badTest

/-- "`a` < `b`" and the like. -/
def compareTwo (op : Compare) (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | [v, w] => compareValues op v w
  | _ => badTest

/-- "`e` is present" -/
def onePresent (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | [v] => .ok (isPresent v)
  | _ => badTest

/-- "`xs` contains `x`" -/
def listHas (vs : List (Value M)) (σ : M.Store) : Except Fault Bool :=
  match vs with
  | [.list r, v] => .ok (isAmong v (M.elems σ r))
  | _ => badTest

/-- "`v` has a [[f]] field" -/
def hasFieldOf (f : Name) (v : Value M) (σ : M.Store) : Except Fault Bool :=
  match v with
  | .record r | .obj r => .ok (isThere (M.field σ r f))
  | .completion .. => .ok (Nat.beq f n%"Type" || Nat.beq f n%"Value" || Nat.beq f n%"Target")
  | _ => badTest

/-- "`v` has an [[f]] internal slot" -/
def hasSlotOf (f : Name) (v : Value M) (σ : M.Store) : Except Fault Bool :=
  match v with
  | .obj r => .ok (isThere (M.field σ r f))
  | _ => badTest

/-- "`v` is" an instance of one of the alternatives. -/
def isOneOfAlts (alts : List AltPattern) (v : Value M) (_ : M.Store) : Except Fault Bool :=
  match v with
  | .node _ n => .ok (matchesAlt n alts)
  | _ => .ok false

/-- The opposite. -/
def negate : Res M Bool → Res M Bool
  | .ok b σ => .ok (!b) σ
  | .fail why σ => .fail why σ

/-- `b` if the first condition holds. -/
def ifTrue (b : M.Store → Res M Bool) : Res M Bool → Res M Bool
  | .ok true σ => b σ
  | r => r

/-- `b` if the first condition does not hold. -/
def ifFalse (b : M.Store → Res M Bool) : Res M Bool → Res M Bool
  | .ok false σ => b σ
  | r => r

mutual
/-- Whether a condition holds, and the store after it. `and` and `or` stop at the first part that
decides. -/
def test (E : Env M) (L : Locals M) : Test → M.Store → Res M Bool
  | .is a b, σ => aboutAll areSame (evalAll E L [a, b] σ)
  | .isOneOf a bs, σ => aboutAll firstIsAmong (evalAll E L (a :: bs) σ)
  | .isA e t, σ => about (fun v σ => .ok (isA E σ t v)) (eval E L e σ)
  | .compare op a b, σ => aboutAll (compareTwo op) (evalAll E L [a, b] σ)
  | .not c, σ => negate (test E L c σ)
  | .and cs, σ => testAll E L cs σ
  | .or cs, σ => testAny E L cs σ
  | .implies c d, σ => ifFalse (fun σ => .ok true σ) (ifTrue (test E L d) (test E L c σ))
  | .isPresent e, σ => aboutAll onePresent (evalArgs E L [e] σ)
  | .hasField e f, σ => about (hasFieldOf f) (eval E L e σ)
  | .hasSlot e f, σ => about (hasSlotOf f) (eval E L e σ)
  | .hasInternalMethod e m, σ => about (fun v σ => .ok (hasInternalMethod E σ m v)) (eval E L e σ)
  | .contains xs x, σ => aboutAll listHas (evalAll E L [xs, x] σ)
  | .isInstanceOf e alts, σ => about (isOneOfAlts alts) (eval E L e σ)
  | .pred p args, σ => aboutAll (fun vs σ => predicate E σ p vs) (evalAll E L args σ)
/-- Whether all the conditions hold. -/
def testAll (E : Env M) (L : Locals M) : List Test → M.Store → Res M Bool
  | [], σ => .ok true σ
  | c :: cs, σ => ifTrue (testAll E L cs) (test E L c σ)
/-- Whether one of the conditions holds. -/
def testAny (E : Env M) (L : Locals M) : List Test → M.Store → Res M Bool
  | [], σ => .ok false σ
  | c :: cs, σ => ifFalse (testAny E L cs) (test E L c σ)
end

end Ecma.Machine
