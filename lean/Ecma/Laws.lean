import Ecma.Ops

/-!
# What a model must satisfy

The laws of spec 011 FR3: for every operation of `Ecma.Ops`, what the specification says it does. A
law speaks about what a value is (`numView`, `strUnits`, `bigInt`, what the store returns), not about
how the model represents it. Every law quotes the sentence it states.

The laws determine every result: two models that satisfy them agree on what every operation returns.
-/

namespace Ecma

/-! ## Numbers -/

/-- The value of _s_ × _m_ × 2^_e_, where _s_ is -1 if `neg` and 1 otherwise. -/
def scaled (neg : Bool) (m : Nat) (e : Int) : Rat :=
  if neg then -((m : Rat) * (2 : Rat) ^ e) else (m : Rat) * (2 : Rat) ^ e

/-- `q` is a finite non-zero value with the significand `m`: "normalized, having the form
_s_ × _m_ × 2^_e_ where _s_ is 1 or -1, _m_ is an integer in the interval from 2^52 (inclusive) to 2^53
(exclusive), and _e_ is an integer in the inclusive interval from -1074 to 971", or "denormalized,
having the form _s_ × _m_ × 2^_e_ where _s_ is 1 or -1, _m_ is an integer in the interval from 0
(exclusive) to 2^52 (exclusive), and _e_ is -1074" (§6.1.6.1). -/
def HasSignificand (q : Rat) (m : Nat) : Prop :=
  ∃ (neg : Bool) (e : Int), q = scaled neg m e ∧
    ((2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971) ∨ (0 < m ∧ m < 2 ^ 52 ∧ e = -1074))

/-- `q` is the value of a finite Number: zero or one of the finite non-zero values (§6.1.6.1). -/
def IsFinite (q : Rat) : Prop := q = 0 ∨ ∃ m, HasSignificand q m

/-- "A finite number has an odd significand if it is non-zero and the integer _m_ used to express it
(in one of the two forms shown above) is odd. Otherwise, it has an even significand." (§6.1.6.1) -/
def OddSignificand (q : Rat) : Prop := ∃ m, HasSignificand q m ∧ m % 2 = 1

/-- "the set of all finite values of the Number type, with *-0*𝔽 removed and with two additional values
added to it that are not representable in the Number type, namely 2^1024 (which is +1 × 2^53 × 2^971)
and -2^1024 (which is -1 × 2^53 × 2^971)" (§6.1.6.1). -/
def Candidate (q : Rat) : Prop := IsFinite q ∨ q = 2 ^ 1024 ∨ q = -2 ^ 1024

/-- "Choose the member of this set that is closest in value to _x_. If two values of the set are
equally close, then the one with an even significand is chosen; for this purpose, the two extra values
2^1024 and -2^1024 are considered to have even significands." (§6.1.6.1) -/
structure Chosen (x q : Rat) : Prop where
  candidate : Candidate q
  closest : ∀ r, Candidate r → (x - q).abs ≤ (x - r).abs
  even : ∀ r, Candidate r → r ≠ q → (x - r).abs = (x - q).abs → ¬ OddSignificand q

/-- "The Number value for _x_" is `v`: "Finally, if 2^1024 was chosen, replace it with *+∞*𝔽; if
-2^1024 was chosen, replace it with *-∞*𝔽; if *+0*𝔽 was chosen, replace it with *-0*𝔽 if and only if
_x_ < 0; any other chosen value is used unchanged." (§6.1.6.1) -/
def NumberValueFor (x : Rat) (v : NumberView) : Prop :=
  ∃ q, Chosen x q ∧
    v = if q = 2 ^ 1024 then .posInf else if q = -2 ^ 1024 then .negInf
        else if q = 0 ∧ x < 0 then .negZero else .real q

namespace NumberView

/-- ℝ(_x_) for a finite Number, and 0 for the others, where it "is not defined" (§5.2.5). -/
def value : NumberView → Rat
  | real q => q
  | _ => 0

/-- "the negation of _x_; that is, compute a Number with the same magnitude but opposite sign"
(Number::unaryMinus, §6.1.6.1.1). -/
def neg : NumberView → NumberView
  | nan => nan
  | posInf => negInf
  | negInf => posInf
  | negZero => real 0
  | real q => if q = 0 then negZero else real (-q)

/-- _x_ < _y_, as Number::lessThan (§6.1.6.1.12) returns *true*. -/
def Lt : NumberView → NumberView → Prop
  | nan, _ => False
  | _, nan => False
  | posInf, _ => False
  | negInf, y => y ≠ negInf
  | _, posInf => True
  | _, negInf => False
  | x, y => x.value < y.value

/-- `r` is _x_ + _y_: Number::add (§6.1.6.1.7), whose last step is "Return 𝔽(ℝ(_x_) + ℝ(_y_))". -/
def Add (x y r : NumberView) : Prop :=
  match x, y with
  | nan, _ | _, nan => r = nan
  | posInf, negInf | negInf, posInf => r = nan
  | posInf, _ | negInf, _ => r = x
  | _, posInf | _, negInf => r = y
  | negZero, negZero => r = negZero
  | x, y => NumberValueFor (x.value + y.value) r

/-- Whether a Number is negative, *-0*𝔽 included; *NaN* is not. -/
def isNeg : NumberView → Bool
  | negInf | negZero => true
  | real q => q < 0
  | _ => false

/-- An infinity or a zero with the sign of a product or quotient. -/
def signed (x y : NumberView) (pos neg : NumberView) : NumberView :=
  if x.isNeg == y.isNeg then pos else neg

/-- Whether a Number is *+0*𝔽 or *-0*𝔽. -/
def isZero : NumberView → Bool
  | negZero => true
  | real q => q = 0
  | _ => false

/-- `r` is _x_ × _y_: Number::multiply (§6.1.6.1.4), whose last step is "Return 𝔽(ℝ(_x_) × ℝ(_y_))". A
zero operand gives a zero with the product's sign, which 𝔽(0) alone would lose. -/
def Mul (x y r : NumberView) : Prop :=
  match x, y with
  | nan, _ | _, nan => r = nan
  | posInf, y | negInf, y => r = if y.isZero then nan else signed x y posInf negInf
  | x, posInf | x, negInf => r = if x.isZero then nan else signed x y posInf negInf
  | x, y => if x.isZero || y.isZero then r = signed x y (real 0) negZero
            else NumberValueFor (x.value * y.value) r

/-- `r` is _x_ / _y_: Number::divide (§6.1.6.1.5), whose last step is "Return 𝔽(ℝ(_x_) / ℝ(_y_))". -/
def Div (x y r : NumberView) : Prop :=
  match x, y with
  | nan, _ | _, nan => r = nan
  | posInf, posInf | posInf, negInf | negInf, posInf | negInf, negInf => r = nan
  | posInf, y | negInf, y => r = signed x y posInf negInf
  | x, posInf | x, negInf => r = signed x y (real 0) negZero
  | x, y =>
    if y.isZero then r = if x.isZero then nan else signed x y posInf negInf
    else if x.isZero then r = signed x y (real 0) negZero
    else NumberValueFor (x.value / y.value) r

end NumberView

/-- _n_, _k_ and _s_ describe a Number with digits of a radix: "_k_ ≥ 1, _radix_^(_k_ - 1) ≤ _s_ <
_radix_^_k_, 𝔽(_s_ × _radix_^(_n_ - _k_)) is _x_" (§6.1.6.1.20, step 5). -/
def Digits (x : NumberView) (radix : Nat) (n : Int) (k s : Nat) : Prop :=
  1 ≤ k ∧ radix ^ (k - 1) ≤ s ∧ s < radix ^ k ∧
    NumberValueFor ((s : Rat) * (radix : Rat) ^ (n - k)) x

/-- `d` is the _n_, _k_ and _s_ of such digits, "and _k_ is as small as possible" (§6.1.6.1.20, step 5). -/
def ShortestDigits (x : NumberView) (radix : Nat) (d : Int × Nat × Nat) : Prop :=
  Digits x radix d.1 d.2.1 d.2.2 ∧ ∀ n k s, Digits x radix n k s → d.2.1 ≤ k

/-! ## The store -/

/-- Whether two property keys are the same value (§5.2.7). -/
def Ops.keyIs (O : Ops) : Key O.toSorts → Key O.toSorts → Bool
  | .str s, .str t => O.strIs s t
  | .sym r, .sym r' => Nat.beq r r'
  | _, _ => false

/-- Everything the store says about one value with identity. -/
structure Contents (O : Ops) where
  kind : Option Name
  field : Name → Val O.toSorts
  elems : List (Val O.toSorts)
  prop : Key O.toSorts → Option (Property O.toSorts)
  propKeys : List (Key O.toSorts)
  binding : O.Str → Option (Binding O.toSorts)
  suspended : List (Frame O.toSorts)

/-- What the store says about the address `r`. -/
def Ops.contents (O : Ops) (σ : O.Store) (r : Ref) : Contents O where
  kind := O.kind σ r
  field := O.field σ r
  elems := O.elems σ r
  prop := O.prop σ r
  propKeys := O.propKeys σ r
  binding := O.binding σ r
  suspended := O.suspended σ r

/-- What there is where nothing was created. -/
def Contents.none (O : Ops) : Contents O where
  kind := .none
  field _ := .absent
  elems := []
  prop _ := .none
  propKeys := []
  binding _ := .none
  suspended := []

/-- The store `σ'` is `σ` with the contents of the address `r` changed to `c`. -/
def Ops.Changed (O : Ops) (σ σ' : O.Store) (r : Ref) (c : Contents O) : Prop :=
  ∀ r', O.contents σ' r' = if r' = r then c else O.contents σ r'

/-! ## The laws -/

/-- What the operations of a model must satisfy (spec 011 FR3). -/
structure Laws (O : Ops) : Prop where
  -- ## Numbers (§6.1.6.1)

  /-- Every Number is one of the values of §6.1.6.1. -/
  numView_finite : ∀ x q, O.numView x = .real q → IsFinite q
  /-- "Values without identity are equal to other values without identity if all of their innate
  characteristics are the same" (§5.2.7). -/
  numIs_iff : ∀ x y, O.numIs x y = true ↔ O.numView x = O.numView y
  numView_nan : O.numView O.numNaN = .nan
  numView_negZero : O.numView O.numNegZero = .negZero
  /-- 𝔽(_x_) is "the Number value for _x_" (§6.1.6.1). -/
  numView_of : ∀ x q, x.rat? = some q → NumberValueFor q (O.numView (O.numOf x))
  /-- "The Number value for +∞ is *+∞*𝔽, and the Number value for -∞ is *-∞*𝔽." (§6.1.6.1) -/
  numView_of_inf : O.numView (O.numOf .posInf) = .posInf ∧ O.numView (O.numOf .negInf) = .negInf
  /-- "The mathematical value of *+0*𝔽 and *-0*𝔽 is the mathematical value 0. The mathematical value of
  non-finite values is not defined." (§5.2.5) -/
  numMath_eq : ∀ x, O.numMath x = match O.numView x with
    | .real q => some (.ofRat q)
    | .negZero => some (.int 0)
    | _ => none
  /-- "compute a Number with the same magnitude but opposite sign" (§6.1.6.1.1). -/
  numView_neg : ∀ x, O.numView (O.numNeg x) = (O.numView x).neg
  /-- "performs addition according to the rules of IEEE 754-2019 binary double-precision arithmetic"
  (§6.1.6.1.7). -/
  numView_add : ∀ x y, (O.numView x).Add (O.numView y) (O.numView (O.numAdd x y))
  /-- "performs multiplication according to the rules of IEEE 754-2019 binary double-precision
  arithmetic" (§6.1.6.1.4). -/
  numView_mul : ∀ x y, (O.numView x).Mul (O.numView y) (O.numView (O.numMul x y))
  /-- "performs division according to the rules of IEEE 754-2019 binary double-precision arithmetic"
  (§6.1.6.1.5). -/
  numView_div : ∀ x y, (O.numView x).Div (O.numView y) (O.numView (O.numDiv x y))
  /-- "If ℝ(_x_) < ℝ(_y_), return *true*" (§6.1.6.1.12). -/
  numLt_iff : ∀ x y, O.numLt x y = true ↔ (O.numView x).Lt (O.numView y)
  /-- "Let _n_, _k_, and _s_ be integers such that _k_ ≥ 1, _radix_^(_k_ - 1) ≤ _s_ < _radix_^_k_,
  𝔽(_s_ × _radix_^(_n_ - _k_)) is _x_, and _k_ is as small as possible." (§6.1.6.1.20, step 5, after the
  steps that return for *NaN*, zeros, negative Numbers and infinities) -/
  numDigits_shortest : ∀ x q radix, O.numView x = .real q → 0 < q → 2 ≤ radix →
    ShortestDigits (O.numView x) radix (O.numDigits x radix)

  -- ## BigInts (§6.1.6.2)

  /-- "BigInts: ECMAScript language values representing arbitrary integers in a one-to-one
  correspondence." (§5.2.5) -/
  bigInt_of : ∀ n, O.bigInt (O.bigOf n) = n
  /-- "Values without identity are equal … if all of their innate characteristics are the same"
  (§5.2.7). -/
  bigIs_iff : ∀ x y, O.bigIs x y = true ↔ O.bigInt x = O.bigInt y

  -- ## Strings (§6.1.4)

  /-- "each element in the String value is treated as a UTF-16 code unit value" (§6.1.4), a 16-bit
  unsigned integer. -/
  strUnits_lt : ∀ s, ∀ u ∈ O.strUnits s, u < 65536
  strUnits_of : ∀ us, (∀ u ∈ us, u < 65536) → O.strUnits (O.strOfUnits us) = us
  strUnits_lit : ∀ u : Utf16, O.strUnits (O.strLit u) = u.units
  /-- "characteristics such as … the length of a sequence" (§5.2.7): Strings are equal when their
  sequences of code units are. -/
  strIs_iff : ∀ s t, O.strIs s t = true ↔ O.strUnits s = O.strUnits t
  /-- "The length of a String is the number of elements (i.e., 16-bit values) within it." (§6.1.4) -/
  strLength_eq : ∀ s, O.strLength s = (O.strUnits s).length
  strUnit_eq : ∀ s i, O.strUnit s i = (O.strUnits s)[i]?
  /-- "the String value whose sequence of code units is the concatenation of the code units (in order)
  of each of the arguments (in order)" (§6.1.4). -/
  strUnits_concat : ∀ s t, O.strUnits (O.strConcat s t) = O.strUnits s ++ O.strUnits t
  /-- "the String value consisting of the consecutive code units of _S_ beginning at index
  _inclusiveStart_ and ending immediately before index _exclusiveEnd_" (§6.1.4). -/
  strUnits_sub : ∀ s a b, O.strUnits (O.strSub s a b) = ((O.strUnits s).take b).drop a

  -- ## The store: creating values with identity (§5.2.7)

  contents_empty : ∀ r, O.contents O.empty r = .none O
  /-- "each value with identity is unique and therefore only equal to itself" (§5.2.7): a new value is
  none of the values there are. -/
  alloc_new : ∀ σ k fs, O.contents σ (O.alloc σ k fs).1 = .none O
  /-- "Any fields that are not explicitly listed are considered to be absent." (§6.2.2) -/
  alloc_contents : ∀ σ k fs, O.Changed σ (O.alloc σ k fs).2 (O.alloc σ k fs).1
    { Contents.none O with kind := some k, field := fun f => (find? f fs).getD .absent }

  -- ## The store: a read returns what was last written there, and a write changes nothing else.
  -- The laws are about addresses where something was created.

  fields_eq : ∀ σ r f, O.field σ r f = (find? f (O.fields σ r)).getD .absent
  setField_eq : ∀ σ r f v, O.kind σ r ≠ none → O.Changed σ (O.setField σ r f v) r
    { O.contents σ r with field := fun f' => if f' = f then v else O.field σ r f' }

  length_eq : ∀ σ r, O.length σ r = (O.elems σ r).length
  elem_eq : ∀ σ r i, O.elem σ r i = (O.elems σ r)[i]?
  setElems_eq : ∀ σ r vs, O.kind σ r ≠ none → O.Changed σ (O.setElems σ r vs) r
    { O.contents σ r with elems := vs }
  setElem_eq : ∀ σ r i v, O.kind σ r ≠ none → O.Changed σ (O.setElem σ r i v) r
    { O.contents σ r with elems := (O.elems σ r).set i v }
  push_eq : ∀ σ r v, O.kind σ r ≠ none → O.Changed σ (O.push σ r v) r
    { O.contents σ r with elems := O.elems σ r ++ [v] }

  /-- An object has a property for a key exactly when the key is among its keys. -/
  prop_isSome : ∀ σ r p, (O.prop σ r p).isSome = (O.propKeys σ r).any (O.keyIs p)
  /-- A new property comes last in the "chronological order of property creation" (§10.1.11.1); a
  replaced one keeps its place. -/
  setProp_eq : ∀ σ r p a, O.kind σ r ≠ none → O.Changed σ (O.setProp σ r p a) r
    { O.contents σ r with
      prop := fun p' => if O.keyIs p' p then some a else O.prop σ r p'
      propKeys := if (O.propKeys σ r).any (O.keyIs p) then O.propKeys σ r
                  else O.propKeys σ r ++ [p] }
  removeProp_eq : ∀ σ r p, O.kind σ r ≠ none → O.Changed σ (O.removeProp σ r p) r
    { O.contents σ r with
      prop := fun p' => if O.keyIs p' p then none else O.prop σ r p'
      propKeys := (O.propKeys σ r).filter fun p' => !O.keyIs p' p }

  setBinding_eq : ∀ σ r n b, O.kind σ r ≠ none → O.Changed σ (O.setBinding σ r n b) r
    { O.contents σ r with
      binding := fun n' => if O.strIs n' n then some b else O.binding σ r n' }
  removeBinding_eq : ∀ σ r n, O.kind σ r ≠ none → O.Changed σ (O.removeBinding σ r n) r
    { O.contents σ r with
      binding := fun n' => if O.strIs n' n then none else O.binding σ r n' }

  setSuspended_eq : ∀ σ r fs, O.kind σ r ≠ none → O.Changed σ (O.setSuspended σ r fs) r
    { O.contents σ r with suspended := fs }

/-- A model: carriers and operations that satisfy the laws. -/
structure Model extends Ops where
  laws : Laws toOps

/-- The values of a model. -/
abbrev Value (M : Model) := Val M.toSorts

end Ecma
