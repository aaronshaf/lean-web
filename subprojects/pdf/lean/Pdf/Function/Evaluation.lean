import Pdf.Filter.Decode
import Pdf.Function.Calculator
import Pdf.Gen.Syntax

/-!
# Functions (ISO 32000-2, 7.10)

A function makes numbers of numbers, and does nothing else (0x4b3eb34c). There are four types of them. All have the entries of table 38, and
each its own (0xc172fc8b, 0x63c1b013, 0x24570e59, 0x8a73e6c8, 0x20b7c4b3). Whoever draws with one that gives no numbers decides what that
means.
-/

namespace Pdf

/-- The values from one number to another. -/
abbrev Range := Rat × Rat

/-- The number that is nearest to one in a range (0x49e589c9, 0x2ac70a38, 0x96321031): `min(max(x, low), high)`. -/
def Range.clip (range : Range) (x : Rat) : Rat := if x < range.1 then range.1 else if range.2 < x then range.2 else x

/-- A function by its type. -/
inductive Function where
  /-- Type 0: samples in a table with a dimension for each input, however many these are (0x2f01e13e). `cells` has how many there are in
  each dimension (table 39, 0x616ab5e9), `encode` where the domain lies in it, and `decode` what the least and the greatest sample are, for
  each output. -/
  | sampled (domain range : List Range) (cells : List Nat) (encode decode : List Range) (bits : Nat) (samples : ByteArray)
  /-- Type 2: `first + xⁿ (last - first)` for each output. -/
  | exponential (domain : List Range) (range : Option (List Range)) (first last : List Rat) (n : Rat)
  /-- Type 3: one function for each part of the domain. -/
  | stitching (domain : List Range) (range : Option (List Range)) (functions : List Function) (bounds : List Rat) (encode : List Range)
  /-- Type 4: a program. -/
  | calculator (domain range : List Range) (program : List Calculator.Instruction)
deriving Inhabited

namespace Function

/-- `Domain` (table 38, 0xf86ceee2): a range for each input. -/
def domain : Function → List Range
  | sampled domain .. | exponential domain .. | stitching domain .. | calculator domain .. => domain

/-- `Range`, a range for each output (table 38, 0x42a87137). Where there is none nothing is clipped (0xb8753dd5, 0x2ffdf5e2). -/
def range? : Function → Option (List Range)
  | sampled _ range .. | calculator _ range .. => some range
  | exponential _ range .. | stitching _ range .. => range

mutual

/-- How many numbers a function gives, if all of its parts give as many (0xc6ea3335, 0xaa9ef994; table 41, 0xad1210c8). -/
def outputs? : Function → Option Nat
  | sampled _ range .. | calculator _ range .. => some range.length
  | exponential _ range first last _ => if first.length = last.length && fits range first.length then some first.length else none
  | stitching _ range functions _ _ => (outputsOfAll? functions).filter (fits range)

def outputsOfAll? : List Function → Option Nat
  | [] => none
  | [function] => function.outputs?
  | function :: rest => do if (← function.outputs?) = (← outputsOfAll? rest) then function.outputs? else none

/-- Whether a range is for so many numbers. -/
def fits (range : Option (List Range)) (count : Nat) : Bool := range.all (·.length = count)

end

/-! ## Values -/

/-- `Interpolate` (7.10.1): the number that lies in one range as another one does in its own. Where that has only one number, it is the
beginning of the other range, as for the parts of a stitching function that have no length (7.10.4: 0x4c9734b7, 0xa0962adf). -/
def interpolate (x : Rat) (of into : Range) : Rat :=
  if of.1 = of.2 then into.1 else into.1 + (x - of.1) * (into.2 - into.1) / (of.2 - of.1)

/-- The sample with a number (0xf1068358, 0x41aa50b0, 0xea494dad, 0x48b7609f; table 39, 0xc3f381dd, 0x2dc382fb): so many bits, the high one
first, right behind those of the sample before it. -/
def sampleAt (samples : ByteArray) (bits index : Nat) : Nat :=
  let first := index * bits
  let last := first + bits
  let bytes := (samples.extract (first / 8) ((last + 7) / 8)).toList
  (bytes.foldl (fun value c => 256 * value + c.toNat) 0 >>> ((8 - last % 8) % 8)) % 2 ^ bits

/-- The value at a place between samples (0xcf9d5bea, 0xb2867f4a). Each dimension has the distance of its neighbors in the data, the sample
before the place, and how far behind that the place is, from 0 to 1. Of a dimension with a place on a sample only this one counts, so no
more samples are asked for than there are. -/
def between (sample : Nat → Rat) : List (Nat × Nat × Rat) → (offset : Nat) → Rat
  | [], offset => sample offset
  | (step, before, part) :: rest, offset =>
    let value := between sample rest (offset + step * before)
    if part = 0 then value else value + part * (between sample rest (offset + step * (before + 1)) - value)

/-- The distances of neighbors in the data for each dimension: the first one varies fastest (7.10.2, 0xf13f084c). -/
def steps : (cells : List Nat) → (step : Nat) → List Nat
  | [], _ => []
  | cells :: rest, step => step :: steps rest (step * cells)

/-- What a sampled function gives: each input lies somewhere in its dimension (0x5e577abd, 0xafcd1c08, 0x39fa5676, 0xe0caf7f3), and with a
single sample it is on that (0xd68acc47). The samples of all outputs stand together, in the order of `Range` (0x9fa578b1), and what is
between them is decoded (0xcb964a1f). -/
def sampledValues (domain : List Range) (outputs : Nat) (cells : List Nat) (encode decode : List Range) (bits : Nat)
    (samples : ByteArray) (inputs : List Rat) : List Rat :=
  let places := ((inputs.zip domain).zip (cells.zip encode)).map fun ((x, domain), cells, encode) =>
    let place := Range.clip (0, (cells : Rat) - 1) (interpolate x domain encode)
    (place.floor.toNat, place - place.floor)
  let dimensions := (steps cells 1).zip places
  ((List.range outputs).zip decode).map fun (output, decode) =>
    let value := between (fun offset => (sampleAt samples bits (offset * outputs + output) : Rat)) dimensions 0
    interpolate value (0, 2 ^ bits - 1) decode

/-- The part of a domain that a number is in (7.10.4: 0x7d234d57, 0xb2555778, table 41, 0xa2ca1d83): each begins with its bound and ends
before the next one, but for the last (0x07de0bcf, 0xe85711e9) and for a first one that has only one number (0xfda13a26). -/
def partOf (domain : Range) (bounds : List Rat) (x : Rat) : Nat :=
  if bounds.head? = some domain.1 && x = domain.1 then 0 else (bounds.takeWhile (· ≤ x)).length

mutual

/-- What a function gives for some numbers, each clipped to its domain (table 38: 0x4336cd1e, 0xf7ea5968) before anything is done with it,
and what comes out to its range (0xa60ae7d4, 0xc51d19be). -/
def values (function : Function) (inputs : List Rat) : Except FunctionFailure (List Rat) :=
  if inputs.length ≠ function.domain.length then .error .arguments
  else match function.valuesInside ((function.domain.zip inputs).map fun (range, x) => range.clip x), function.range? with
    | .ok found, some range => if found.length = range.length then .ok ((range.zip found).map fun (range, x) => range.clip x)
      else .error .results
    | found, _ => found
termination_by (sizeOf function, 1)

/-- The same for numbers that are in the domain, and before the results are clipped. -/
def valuesInside (function : Function) (inputs : List Rat) : Except FunctionFailure (List Rat) :=
  match function with
  | sampled domain range cells encode decode bits samples =>
    .ok (sampledValues domain range.length cells encode decode bits samples inputs)
  -- Table 40: 0x76619346, 0xa1986cc7, 0x5d81a31a.
  | exponential _ _ first last n => do
    let power ← Function.power (inputs.headD 0) n
    return (first.zip last).map fun (a, b) => a + power * (b - a)
  | stitching domain _ functions bounds encode =>
    let x := inputs.headD 0
    let domain := domain.headD (0, 0)
    let part := partOf domain bounds x
    -- 0xbddf93f4, table 41, 0xfaf607ed
    let own : Range := ((domain.1 :: bounds)[part]?.getD domain.1, bounds[part]?.getD domain.2)
    valuesOfPart functions part (interpolate x own (encode[part]?.getD (0, 0)))
  -- The inputs are the first items on the stack, and what is there at the end are the outputs (0x0c35b267, 0x0b435fd0).
  | calculator _ range program => do
    let stack ← Calculator.runAll program (inputs.reverse.map .real)
    match stack.reverse.mapM Calculator.Item.number? with
    | some found => if found.length = range.length then .ok found else .error .results
    | none => .error .results
termination_by (sizeOf function, 0)

/-- What the function with a number gives (0x6040c743). -/
def valuesOfPart (functions : List Function) (part : Nat) (x : Rat) : Except FunctionFailure (List Rat) :=
  match functions, part with
  | [], _ => .error .arguments
  | function :: _, 0 => function.values [x]
  | _ :: rest, part + 1 => valuesOfPart rest part x
termination_by (sizeOf functions, 0)

end

/-! ## Reading -/

/-- What is wrong with a function: its dictionary is none of these. -/
def wrong : Stop := .wrong ⟨0, .function⟩

/-- The numbers of an array. -/
def numbers? (place : Place) (object : Object) : Option (List Rat) :=
  match place.follow object with
  | .array items => items.mapM fun item => (place.follow item).number?
  | _ => none

/-- The ranges that an array has, two numbers for each. -/
def ranges? (place : Place) (object : Object) : Option (List Range) := do
  let numbers ← numbers? place object
  guard (numbers.length % 2 = 0)
  return pairs numbers
where
  pairs : List Rat → List Range
    | a :: b :: rest => (a, b) :: pairs rest
    | _ => []

/-- A function, with those that it is made of. `depth` says how many can be in each other, and `left` how many more there can be in all; how
many are left after it comes back beside it. A function that has itself in it ends there, too. -/
def readFrom (place : Place) (limits : Limits) : (depth : Nat) → (left : Nat) → (object : Object) → Except Stop (Function × Nat)
  | 0, _, _ | _, 0, _ => .error (.limit "functions in a function")
  | depth + 1, left + 1, object => do
    let object := place.follow object
    let entries := object.entries
    let some (value : Object) := Gen.Function.get place entries Gen.Function.FunctionType | throw wrong
    let areRanges (all : List Range) := all.all fun (low, high) => low ≤ high
    let some domain := (Gen.Function.get place entries Gen.Function.Domain).bind (ranges? place) | throw wrong
    let range ← match Gen.Function.get place entries Gen.Function.Range with
      | some range => match ranges? place range with
        | some range => if areRanges range then pure (some range) else throw wrong
        | none => throw wrong
      | none => pure none
    if domain.isEmpty || !areRanges domain then throw wrong
    let data : Except Stop ByteArray := match object with
      | .stream entries data => decoded place entries data limits
      | _ => .error wrong
    let (function, left) ← match value, range with
      | .integer 0, some range =>
        let get (entry : Entry) := Gen.SampledFunction.get place entries entry
        let cells := (((get Gen.SampledFunction.Size).bind (numbers? place)).getD []).map fun size => if size.den = 1 then size.num.toNat
          else 0
        let some (.integer bits) := get Gen.SampledFunction.BitsPerSample | throw wrong
        -- `Order` 3 asks for cubic splines (table 39, 0xf3eed095), and the text does not say which ones: there is a line between two
        -- samples then, as there has to be with less than four of them (0xcd44f90b; `docs/open-points.md`).
        let encode := ((get Gen.SampledFunction.Encode).bind (ranges? place)).getD (cells.map fun (count : Nat) =>
          ((0 : Rat), (count : Rat) - 1))
        let decode := ((get Gen.SampledFunction.Decode).bind (ranges? place)).getD range
        -- What else the stream has says how its data are read (table 39, 0x460e4229), and there are enough of them (0xf1c97a33,
        -- 0x72a6dbfd).
        let samples ← data
        let isWhole := cells.length = domain.length && encode.length = domain.length && decode.length = range.length && !cells.contains 0
          && [1, 2, 4, 8, 12, 16, 24, 32].contains bits
          && cells.foldl (· * ·) 1 * range.length * bits.toNat ≤ 8 * samples.size
        if isWhole then pure (Function.sampled domain range cells encode decode bits.toNat samples, left) else throw wrong
      | .integer 2, range =>
        let get (entry : Entry) := (Gen.ExponentialFunction.get place entries entry).bind (numbers? place)
        let n := (Gen.ExponentialFunction.get place entries Gen.ExponentialFunction.N).bind Object.number?
        match get Gen.ExponentialFunction.C0, get Gen.ExponentialFunction.C1, n, domain with
        | some first, some last, some n, [own] =>
          -- What `x` can be (7.10.3, 0x8dfcb630).
          let isInside := (n.den = 1 || 0 ≤ own.1) && (0 ≤ n || 0 < own.1 || own.2 < 0)
          if isInside then pure (Function.exponential domain range first last n, left) else throw wrong
        | _, _, _, _ => throw wrong
      | .integer 3, range =>
        let get (entry : Entry) := (Gen.StitchingFunction.get place entries entry).map place.follow
        let some (.array parts) := get Gen.StitchingFunction.Functions | throw wrong
        let (functions, left) ← parts.foldlM (init := (([] : List Function), left)) fun (before, left) part => do
          let (function, left) ← readFrom place limits depth left part
          return (function :: before, left)
        let functions := functions.reverse
        match (get Gen.StitchingFunction.Bounds).bind (numbers? place), (get Gen.StitchingFunction.Encode).bind (ranges? place), domain with
        | some bounds, some encode, [own] =>
          -- Of `k` functions with an input each there are `k - 1` bounds, in their order and in the domain (0x139eedea, 0xa188301c,
          -- 0x25a94957; table 41: 0x9c54e208, 0x9c835758).
          let all := own.1 :: bounds ++ [own.2]
          let areInOrder := bounds.length + 1 = functions.length && encode.length = functions.length && (own.1 < own.2 || bounds.isEmpty)
            && (bounds.zip (bounds.drop 1)).all (fun (a, b) => a < b) && (all.zip (all.drop 1)).all fun (a, b) => a ≤ b
          if areInOrder && functions.all (·.domain.length = 1) then pure (Function.stitching domain range functions bounds encode, left)
          else throw wrong
        | _, _, _ => throw wrong
      -- Both ranges have to be there (0x87d9cf25).
      | .integer 4, some range => pure (Function.calculator domain range (← Calculator.program (← data) limits), left)
      | _, _ => throw wrong
    if function.outputs?.isNone then throw wrong
    return (function, left)

/-- The function that an object is (7.10.1): a dictionary, or a stream for the types 0 and 4. -/
def read (place : Place) (object : Object) (limits : Limits := {}) : Except Stop Function :=
  (readFrom place limits limits.depth limits.functions object).map (·.1)

/-! ## What holds for all functions (spec 070 FR22) -/

/-- spec 070 FR9: a number that is clipped to a range lies in it. -/
theorem Range.clip_isInside {range : Range} (h : range.1 ≤ range.2) (x : Rat) : range.1 ≤ range.clip x ∧ range.clip x ≤ range.2 := by
  unfold Range.clip
  split
  · exact ⟨Rat.le_refl, h⟩
  · split
    · exact ⟨h, Rat.le_refl⟩
    · exact ⟨Rat.not_lt.mp ‹_›, Rat.not_lt.mp ‹_›⟩

/-- spec 070 FR9, FR22: every function answers for all numbers, with numbers or with why there are none: each has less in it than the one
that it is a part of, and a program has no loops. Where it has a range, it gives a number for each of its pairs, and each of them lies
there. -/
theorem functions_total {function : Function} {inputs outputs : List Rat} {range : List Range} (h : function.values inputs = .ok outputs)
    (has : function.range? = some range) (ordered : ∀ own ∈ range, own.1 ≤ own.2) :
    outputs.length = range.length ∧ ∀ i (hi : i < outputs.length) (hr : i < range.length), range[i].1 ≤ outputs[i]
        ∧ outputs[i] ≤ range[i].2 := by
  unfold values at h
  split at h
  · cases h
  · rw [has] at h
    split at h
    · rename_i found own is same
      cases same
      split at h
      · rename_i length
        cases h
        refine ⟨by simp [length], fun i hi hr => ?_⟩
        simpa using Range.clip_isInside (ordered _ (List.getElem_mem hr)) _
      · cases h
    · rename_i none
      cases hv : function.valuesInside ((function.domain.zip inputs).map fun (range, x) => range.clip x) with
      | error failure => rw [hv] at h; cases h
      | ok found => exact absurd rfl (none found range hv)

end Function
end Pdf
