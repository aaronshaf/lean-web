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
  | .extensibleObject => match v with
    | .obj r => match M.field σ r n%"Extensible" with
      | .bool true => true
      | _ => false
    | _ => false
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
  | .hasUseStrictDirective, _ => .error (.unsupported n%"Use Strict Directive")
  | .sameNode, [a, b] => .ok (isSame a b)
  | .hasOwnProperty, [.obj o, k] => match k.key? with
    | some k => .ok (M.prop σ o k).isSome
    | none => badTest
  | .isDataProperty, args => propertyIs (fun | .data .. => true | _ => false) args σ
  | .isAccessorProperty, args => propertyIs (fun | .accessor .. => true | _ => false) args σ
  | .hasBinding, [.record env, .str n] => .ok (M.binding σ env n).isSome
  | .isUninitialized, args => bindingIs (fun | .direct .absent _ _ _ => true | _ => false) args σ
  | .isMutable, args => bindingIs (fun | .direct _ m _ _ => m | _ => false) args σ
  | .isStrictBinding, args => bindingIs (fun | .direct _ _ s _ => s | .indirect .. => true) args σ
  | .isDeletable, args => bindingIs (fun | .direct _ _ _ d => d | _ => false) args σ
  | .isIndirect, args => bindingIs (fun | .indirect .. => true | _ => false) args σ
  | .contextStackEmpty, [] => .ok E.context.isEmpty
  | .isSuspended, [_] => .ok false
  | .hostSupports, _ => .ok M.annexB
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

/-! ## Expressions -/

/-- The locals of an algorithm. -/
abbrev Locals (M : Model) := Array (Value M)

/-- The value of a local. Reading one that has no value yet is an error, except to ask whether a
parameter is present. -/
def local? (L : Locals M) (i : Nat) : Value M := L.toList.getD i .absent

/-- The values of the captured locals. -/
def capture (L : Locals M) : List Nat → List (Value M)
  | [] => []
  | i :: is => local? L i :: capture L is

/-- `v.[[f]]`: a field of a Record, an internal slot of an object, or the [[Description]] of a
Symbol. -/
def getField (f : Name) (σ : M.Store) : Value M → Res M (Value M)
  | .record r => Prim.fieldOf σ r f
  | .obj r => Prim.fieldOf σ r f
  | .sym r => Prim.fieldOf σ r f
  | .completion t v w =>
    match Nat.beq f n%"Value" with
    | true => .ok v σ
    | false => match Nat.beq f n%"Type" with
      | true => .ok (.enum t) σ
      | false => match Nat.beq f n%"Target" with
        | true => .ok w σ
        | false => .fail (.stuck f)
  | _ => .fail (.stuck f)

/-- A new Record (§6.2.2). A Completion Record is a value; every other Record is in the store. -/
def newRecordOf (schema : Name) (fields : List Name) (values : List (Value M)) (σ : M.Store) :
    Res M (Value M) :=
  match Nat.beq schema n%"Completion Record" with
  | true => match fields.zip values |>.lookup n%"Type", fields.zip values |>.lookup n%"Value",
      fields.zip values |>.lookup n%"Target" with
    | some (.enum t), some v, some w => match v with
      | .completion .. => .fail (.stuck n%"nested Completion Record")
      | _ => .ok (.completion t v w) σ
    | _, _, _ => .fail (.stuck n%"Completion Record")
  | false => match M.alloc σ schema (fields.zip values) with
    | (r, σ) => .ok (.record r) σ

mutual
/-- The value of an expression, and the store after it. -/
def eval (E : Env M) (L : Locals M) : Exp → M.Store → Res M (Value M)
  | .var i, σ => match local? L i with
    | .absent => .fail (.stuck n%"no value")
    | v => .ok v σ
  | .lit l, σ => match literal E σ l with
    | .ok v => .ok v σ
    | .error why => .fail why
  | .list items, σ => match evalAll E L items σ with
    | .ok vs σ => Prim.newList vs σ
    | .fail why => .fail why
  | .record schema fields values, σ => match evalAll E L values σ with
    | .ok vs σ => newRecordOf schema fields vs σ
    | .fail why => .fail why
  | .field e f, σ => match eval E L e σ with
    | .ok v σ => getField f σ v
    | .fail why => .fail why
  | .index e i, σ => match eval E L e σ with
    | .ok (.list r) σ => match eval E L i σ with
      | .ok (.math (.int (.ofNat n))) σ => match M.elem σ r n with
        | some v => .ok v σ
        | none => .fail (.stuck n%"List index")
      | .ok _ _ => .fail (.stuck n%"List index")
      | .fail why => .fail why
    | .ok _ _ => .fail (.stuck n%"not a List")
    | .fail why => .fail why
  | .prim p args, σ => match evalArgs E L args σ with
    | .ok vs σ => Prim.run p E vs σ
    | .fail why => .fail why
  | .closure a captures, σ => .ok (.closure a (capture L captures)) σ
  | .elements e, σ => match eval E L e σ with
    | .ok (.list r) σ => .ok (.rest (M.elems σ r)) σ
    | .ok _ _ => .fail (.stuck n%"not a List")
    | .fail why => .fail why
/-- The values of expressions, from left to right. -/
def evalAll (E : Env M) (L : Locals M) : List Exp → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | e :: es, σ => match eval E L e σ with
    | .ok v σ => match evalAll E L es σ with
      | .ok vs σ => .ok (v :: vs) σ
      | .fail why => .fail why
    | .fail why => .fail why
/-- The values of arguments, from left to right. An optional parameter that is not present can be passed
on, and is then not present there either. -/
def evalArgs (E : Env M) (L : Locals M) : List Exp → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | .var i :: es, σ => match evalArgs E L es σ with
    | .ok vs σ => .ok (local? L i :: vs) σ
    | .fail why => .fail why
  | e :: es, σ => match eval E L e σ with
    | .ok v σ => match evalArgs E L es σ with
      | .ok vs σ => .ok (v :: vs) σ
      | .fail why => .fail why
    | .fail why => .fail why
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
  | .error why => .fail why

/-- Whether one of the values satisfies `f`. -/
def someOf (f : Value M → M.Store → Res M Bool) : List (Value M) → M.Store → Res M Bool
  | [], σ => .ok false σ
  | v :: vs, σ => match f v σ with
    | .ok true σ => .ok true σ
    | .ok false σ => someOf f vs σ
    | .fail why => .fail why

/-- Whether each of the values satisfies `f`. -/
def eachOf (f : Value M → M.Store → Res M Bool) : List (Value M) → M.Store → Res M Bool
  | [], σ => .ok true σ
  | v :: vs, σ => match f v σ with
    | .ok true σ => eachOf f vs σ
    | .ok false σ => .ok false σ
    | .fail why => .fail why

mutual
/-- Whether a condition holds, and the store after it. `and` and `or` stop at the first part that
decides. -/
def test (E : Env M) (L : Locals M) : Test → M.Store → Res M Bool
  | .is a b, σ => match evalAll E L [a, b] σ with
    | .ok [v, w] σ => .ok (isSame v w) σ
    | .ok _ _ => .fail (.stuck n%"arguments")
    | .fail why => .fail why
  | .isOneOf a bs, σ => match eval E L a σ with
    | .ok v σ => match evalAll E L bs σ with
      | .ok ws σ => .ok (isAmong v ws) σ
      | .fail why => .fail why
    | .fail why => .fail why
  | .isA e t, σ => match eval E L e σ with
    | .ok v σ => .ok (isA E σ t v) σ
    | .fail why => .fail why
  | .compare op a b, σ => match evalAll E L [a, b] σ with
    | .ok [v, w] σ => .ofExcept σ (compareValues op v w)
    | .ok _ _ => .fail (.stuck n%"arguments")
    | .fail why => .fail why
  | .not c, σ => match test E L c σ with
    | .ok b σ => .ok (!b) σ
    | .fail why => .fail why
  | .and cs, σ => testAll E L cs σ
  | .or cs, σ => testAny E L cs σ
  | .implies c d, σ => match test E L c σ with
    | .ok true σ => test E L d σ
    | .ok false σ => .ok true σ
    | .fail why => .fail why
  | .isPresent e, σ => match evalArgs E L [e] σ with
    | .ok [v] σ => .ok (isPresent v) σ
    | .ok _ _ => .fail (.stuck n%"arguments")
    | .fail why => .fail why
  | .hasField e f, σ => match eval E L e σ with
    | .ok (.record r) σ => .ok (isThere (M.field σ r f)) σ
    | .ok (.completion ..) σ => .ok
        (Nat.beq f n%"Type" || Nat.beq f n%"Value" || Nat.beq f n%"Target") σ
    | .ok (.obj r) σ => .ok (isThere (M.field σ r f)) σ
    | .ok _ _ => .fail (.stuck n%"argument types")
    | .fail why => .fail why
  | .hasSlot e f, σ => match eval E L e σ with
    | .ok (.obj r) σ => .ok (isThere (M.field σ r f)) σ
    | .ok _ _ => .fail (.stuck n%"argument types")
    | .fail why => .fail why
  | .hasInternalMethod e m, σ => match eval E L e σ with
    | .ok v σ => .ok (hasInternalMethod E σ m v) σ
    | .fail why => .fail why
  | .contains xs x, σ => match evalAll E L [xs, x] σ with
    | .ok [.list r, v] σ => .ok (isAmong v (M.elems σ r)) σ
    | .ok _ _ => .fail (.stuck n%"argument types")
    | .fail why => .fail why
  | .exists_ slot xs c, σ => match eval E L xs σ with
    | .ok (.list r) σ => someOf (fun v => test E (L.setIfInBounds slot v) c) (M.elems σ r) σ
    | .ok _ _ => .fail (.stuck n%"not a List")
    | .fail why => .fail why
  | .forall_ slot xs c, σ => match eval E L xs σ with
    | .ok (.list r) σ => eachOf (fun v => test E (L.setIfInBounds slot v) c) (M.elems σ r) σ
    | .ok _ _ => .fail (.stuck n%"not a List")
    | .fail why => .fail why
  | .isInstanceOf e alts, σ => match eval E L e σ with
    | .ok (.node _ n) σ => .ok (matchesAlt n alts) σ
    | .ok _ σ => .ok false σ
    | .fail why => .fail why
  | .pred p args, σ => match evalAll E L args σ with
    | .ok vs σ => .ofExcept σ (predicate E σ p vs)
    | .fail why => .fail why
/-- Whether all the conditions hold. -/
def testAll (E : Env M) (L : Locals M) : List Test → M.Store → Res M Bool
  | [], σ => .ok true σ
  | c :: cs, σ => match test E L c σ with
    | .ok true σ => testAll E L cs σ
    | .ok false σ => .ok false σ
    | .fail why => .fail why
/-- Whether one of the conditions holds. -/
def testAny (E : Env M) (L : Locals M) : List Test → M.Store → Res M Bool
  | [], σ => .ok false σ
  | c :: cs, σ => match test E L c σ with
    | .ok true σ => .ok true σ
    | .ok false σ => testAny E L cs σ
    | .fail why => .fail why
end

end Ecma.Machine
