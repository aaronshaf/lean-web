import Images.Gen.Jpeg.Charts
import Images.Jpeg.Model

/-!
# One unit of a scan (T.81, annexes F, G and H)

A decoder gets the numbers of a unit from a scan by the charts of T.81: 64 coefficients of a block, some of them in a progressive scan, or the difference of one sample. Annex G has charts
for the encoder only, and says that a decoder does each step of them in reverse (§G.2), which is what `Progressive` does here box by box; annex H says the same without charts (§H.2.2).
-/

namespace Images.Jpeg

open Images.Gen.Jpeg

/-! ## What a unit is decoded with -/

/-- What a scan of the frame's process has in it. -/
structure Now where
  frame : Frame
  scan : Scan
  /-- The place of its component in the scan, that component, and the place of the unit among its units. -/
  part : ScanComponent
  component : Component
  unit : DataUnit
  index : Nat
deriving Inhabited

/-- The unit that comes next: the N-th of the minimum coded unit at which the scan is. -/
def now (N : Int) : M Now := do
  let d := (← get).d
  let some frame := d.frame | nowhere
  let scan := d.scan
  let unit := scan.order.unit scan.done (N.toNat - 1)
  let member := scan.members.getD unit.component 0
  let component := frame.components.getD member default
  return { frame, scan, part := scan.header.components.getD unit.component default, component, unit, index := unit.y * component.across + unit.x }

/-- The numbers of a unit of a component, `size` of them. -/
def numbersOf (m : Machine) (member size index : Nat) : Numbers :=
  let all := m.values.getD member #[]
  .ofFn fun k : Fin size => all[index * size + k.val]?

/-- Put the numbers of a unit back. -/
def store (member size index : Nat) (numbers : Numbers) : M Unit := modify fun m =>
  let values := m.values.modify member fun all => Nat.fold size (fun k _ all => all.setIfInBounds (index * size + k) ((numbers.getD k none).getD 0)) all
  { m with values }

/-! ## Tables of codes -/

/-- The Huffman table for a class, 0 or 1, and a place. -/
def codesAt (kind place : Nat) : M Codes := fun m =>
  let all := if kind = 0 then m.d.installed.dc else m.d.installed.ac
  match all.getD place none with
  | some codes => .ok codes m
  | none => .error (.noTable kind place) m

/-- Take a table for the next codes that are decoded. -/
def useCodes (kind place : Nat) : M Unit := do
  let c ← codesAt kind place
  registers fun r => { r with HUFFVAL := c.HUFFVAL, MINCODE := c.MINCODE, MAXCODE := c.MAXCODE, VALPTR := c.VALPTR }

/-- The value of the next code of a table, and the number of so many bits behind it. -/
def decodeValue (kind place : Nat) : M Int := do useCodes kind place; DECODE

/-- A difference with the category that comes before it, `T`, and as many bits behind that (§F.2.2.1). No bits follow the category 16 of the lossless process, which is 32768 alone
(§H.1.2.2). -/
def decodeDifference (place : Nat) : M Int := do
  let T ← decodeValue 0 place
  if T = 16 then return 32768
  EXTEND (← RECEIVE T) T

/-! ## Where the statistics of a table are

The lists of the charts have those of every table of a scan one after the other: four tables for differences, then four for AC coefficients, and the one context behind them all
whose estimate stays. -/

/-- How many places a table for differences has, and one for AC coefficients, by the process and what the scan does. -/
def differencePlaces : Process → Nat
  | .lossless => losslessPlaces
  | _ => dcPlaces

def areaOf (process : Process) (kind place : Nat) : Nat :=
  if kind = 0 then place * differencePlaces process else 4 * differencePlaces process + place * acPlaces

def allPlaces (process : Process) : Nat := 4 * differencePlaces process + 4 * acPlaces + 1

/-- Take the contexts for the next decisions. -/
def useContexts (process : Process) (kind place : Nat) (model : Model) : M Unit := modify fun m => { m with model, area := areaOf process kind place }

/-- The bounds of a table's classes. -/
def conditionsAt (place : Nat) : M Conditions := do return (← get).d.installed.conditions.getD place {}

/-! ## Blocks (annexes F and G) -/

namespace Sequential

/-- The DC difference of a block (§F.2.2.1, §F.2.4.1). -/
def difference (n : Now) : M Int := do
  let Td := n.part.Td
  if n.frame.coding.isArithmetic then
    useContexts n.frame.coding.process 0 Td (dcModel (← conditionsAt Td) (n.scan.differences.getD n.unit.component 0))
    Decode_DC_DIFF
    ask (·.DIFF)
  else decodeDifference Td

/-- The value before it, and the difference before it, are those of the same component (§F.2.1.3.1, §F.1.4.4.1.2). -/
def remember (member : Nat) (value difference : Int) : M Unit := modify fun m =>
  { m with d := { m.d with scan := { m.d.scan with before := m.d.scan.before.setIfInBounds member value, differences := m.d.scan.differences.setIfInBounds member difference } } }

/-- The DC coefficient: `ZZ(0) = PRED + DIFF` (§F.2.1.3.1). In a differential frame it is coded without a prediction (§J.2.3.1). -/
def dc (n : Now) : M Int := do
  let diff ← difference n
  let value := if n.frame.coding.isDifferential then diff else n.scan.before.getD n.unit.component 0 + diff
  remember n.unit.component value diff
  return value

/-- The AC coefficients. What no code says is 0 (§F.2.1.3.2). -/
def ac (n : Now) (first last : Nat) : M Unit := do
  let Ta := n.part.Ta
  registers fun r => { r with Kmin := first, Se := last, ZZ := r.ZZ.fill first last 0 }
  if n.frame.coding.isArithmetic then
    useContexts n.frame.coding.process 1 Ta (acModel (← conditionsAt Ta).Kx)
    Arithmetic.Decode_AC_coefficients
  else
    useCodes 1 Ta
    Huffman.Decode_AC_coefficients

/-- A block of a sequential frame: its DC coefficient, then the others (§F.2.1.2). -/
def block (n : Now) : M Unit := do
  let value ← dc n
  ac n 1 63
  keep "ZZ" (·.ZZ) 0 fun r put => { r with ZZ := put r.ZZ value }

end Sequential

namespace Progressive

/-- The next decision with the estimate that stays, or the next bit. -/
def bit (n : Now) : M Int := do if n.frame.coding.isArithmetic then Decode (← stays) else NEXTBIT

/-- The first scan of the DC coefficients gives them without their lowest Al bits, and each later one gives the next bit (§G.1.1.2.1, §G.1.2.1, §G.1.3.1). -/
def dc (n : Now) : M Unit := do
  let h := n.scan.header
  if h.Ah = 0 then
    let value ← Sequential.dc n
    keep "ZZ" (·.ZZ) 0 fun r put => { r with ZZ := put r.ZZ (scaled h.Al value) }
  else
    let value ← look "ZZ" (·.ZZ) 0
    let next ← bit n
    keep "ZZ" (·.ZZ) 0 fun r put => { r with ZZ := put r.ZZ (value + scaled h.Al next) }

/-- The first scan of a band with Huffman codes, which reverses figures G.3 to G.6: a run of blocks that have no more coefficients is EOBRUN, with the block itself (§G.1.2.2). -/
def firstBand (n : Now) : M Unit := do
  let h := n.scan.header
  if 0 < (← ask (·.EOBRUN)) then registers fun r => { r with EOBRUN := r.EOBRUN - 1 }
  else
    useCodes 1 n.part.Ta
    chart 1 fun
      -- The next code: how many zeros, and the category of what stands behind them.
      | 1 => do
        let RS ← DECODE
        registers fun r => { r with RS, SSSS := RS % 16, R := SRL RS 4 }
        goto (← ask fun r => if r.SSSS ≠ 0 then 2 else if r.R = 15 then 3 else 4)
      | 2 => do
        registers fun r => { r with K := r.K + r.R }
        let value ← RECEIVE (← ask (·.SSSS))
        let value ← EXTEND value (← ask (·.SSSS))
        if (h.Se : Int) < (← ask (·.K)) then throw (.nothing "ZZ" (← ask (·.K)))
        keep "ZZ" (·.ZZ) (← ask (·.K)) fun r put => { r with ZZ := put r.ZZ (scaled h.Al value) }
        goto (← ask fun r => if r.K = h.Se then 6 else 5)
      -- Sixteen zeros.
      | 3 => do
        registers fun r => { r with K := r.K + 16 }
        goto (← ask fun r => if h.Se < r.K then 6 else 1)
      -- The run of blocks has the number that the bits behind its code give (table G.1), and this block is one of them.
      | 4 => do
        let more ← RECEIVE (← ask (·.R))
        registers fun r => { r with EOBRUN := 2 ^ r.R.toNat + more - 1 }
        goto 6
      | 5 => do
        registers fun r => { r with K := r.K + 1 }
        goto 1
      | 6 => done ()
      | _ => nowhere

/-- The next bit of a coefficient that is not 0: its magnitude gets one more (§G.1.2.3). -/
def correct (n : Now) (K : Nat) (value : Int) : M Unit := do
  if (← bit n) = 1 then
    let more := scaled n.scan.header.Al 1
    keep "ZZ" (·.ZZ) K fun r put => { r with ZZ := put r.ZZ (if 0 < value then value + more else value - more) }

/-- Go over coefficients from K on: each one that is not 0 gets its bit, and it ends at the zero with this number, counted from 0, or behind the last coefficient (§G.1.2.3). It gives
where it ends. -/
def over (n : Now) (zeros : Nat) : (count K : Nat) → M Nat
  | 0, K => return K
  | count + 1, K => do
    let value ← look "ZZ" (·.ZZ) K
    if value ≠ 0 then
      correct n K value
      over n zeros count (K + 1)
    else match zeros with
      | 0 => return K
      | zeros + 1 => over n zeros count (K + 1)

/-- A later scan of a band with Huffman codes, which reverses figures G.7 to G.9 (§G.1.2.3). The bit of the new coefficient is its sign, 1 for a positive one, and stands before the bits
of those that it goes over. -/
def laterBand (n : Now) : M Unit := do
  let h := n.scan.header
  let whole := h.Se + 1
  if 0 < (← ask (·.EOBRUN)) then
    registers fun r => { r with EOBRUN := r.EOBRUN - 1 }
    let _ ← over n 64 (whole - h.Ss) h.Ss
  else
    useCodes 1 n.part.Ta
    codes h whole (whole - h.Ss) h.Ss
where
  codes (h : ScanHeader) (whole : Nat) : (count K : Nat) → M Unit
    | 0, _ => return
    | count + 1, K => do
      if whole ≤ K then return
      let RS ← DECODE
      let (R, SSSS) := ((SRL RS 4).toNat, RS % 16)
      if SSSS = 0 then
        if R = 15 then
          -- Sixteen zeros.
          codes h whole count ((← over n 15 (whole - K) K) + 1)
        else
          let more ← RECEIVE R
          registers fun r => { r with EOBRUN := 2 ^ R + more - 1 }
          let _ ← over n 64 (whole - K) K
      else
        let sign ← NEXTBIT
        let K ← over n R (whole - K) K
        if whole ≤ K then throw (.nothing "ZZ" K)
        keep "ZZ" (·.ZZ) K fun r put => { r with ZZ := put r.ZZ (scaled h.Al (if sign = 1 then 1 else -1)) }
        codes h whole count (K + 1)

/-- The place behind the last coefficient of a band that is not 0, or its first one: EOBx (§G.1.3.3). -/
def endOf (ZZ : Numbers) (Ss Se : Nat) : Nat := Nat.fold (Se + 1 - Ss) (fun i _ last => if (ZZ.getD (Ss + i) none).getD 0 ≠ 0 then Ss + i + 1 else last) Ss

/-- A later scan of a band with arithmetic coding, which reverses figures G.10 and G.11 (§G.1.3.3). No decision about the end of the band comes where the scans before it have a coefficient. -/
def laterBandOfDecisions (n : Now) : M Unit := do
  let h := n.scan.header
  let EOBx := endOf (← ask (·.ZZ)) h.Ss h.Se
  registers fun r => { r with Kmin := h.Ss, Se := h.Se, EOBx, K := h.Ss }
  useContexts n.frame.coding.process 1 n.part.Ta refinedModel
  chart 2 fun
    | 2 => do goto (← ask fun r => if r.K < r.EOBx then 8 else 3)
    | 3 => do goto (if (← Decode (← SE)) = 1 then 12 else 8)
    | 6 => do
      registers fun r => { r with K := r.K + 1 }
      goto 2
    | 7 => do
      registers fun r => { r with K := r.K + 1 }
      goto 8
    -- What stands here is known when an earlier scan had it: then its next bit comes, and otherwise whether it is 0, and its sign.
    | 8 => do
      let K ← ask (·.K)
      let value ← look "ZZ" (·.ZZ) K
      if value ≠ 0 then
        let more := scaled h.Al 1
        if (← Decode (← SC)) = 1 then keep "ZZ" (·.ZZ) K fun r put => { r with ZZ := put r.ZZ (if 0 < value then value + more else value - more) }
        goto 11
      else if (← Decode (← S0)) = 0 then goto 7
      else
        let sign ← Decode (← SS)
        keep "ZZ" (·.ZZ) K fun r put => { r with ZZ := put r.ZZ (scaled h.Al (if sign = 1 then -1 else 1)) }
        goto 11
    | 11 => do goto (← ask fun r => if r.K = r.Se then 12 else 6)
    | 12 => done ()
    | _ => nowhere

/-- What a scan of a progressive frame has of a block: the DC coefficient, or a band of the others (§G.1.1.1). -/
def block (n : Now) : M Unit := do
  let h := n.scan.header
  registers fun r => { r with K := h.Ss, Kmin := h.Ss, Se := h.Se, Ss := h.Ss }
  if h.Ss = 0 then dc n
  else if h.Ah = 0 then
    if n.frame.coding.isArithmetic then
      Sequential.ac n h.Ss h.Se
      registers fun r => { r with ZZ := r.ZZ.mapIdx fun k value => if h.Ss ≤ k ∧ k ≤ h.Se then value.map (scaled h.Al) else value }
    else firstBand n
  else if n.frame.coding.isArithmetic then laterBandOfDecisions n
  else laterBand n

end Progressive

/-! ## Samples (annex H) -/

namespace Lossless

/-- What a sample is predicted from (§H.1.2.1). In the first line of a restart interval it is the sample to the left, whatever the selection is, and `2^(P - Pt - 1)` where there is none. At the
beginning of each other line it is the one above. A differential frame has no prediction (§J.1.3.2, §J.2.3.2). The interval begins in this line of the component, or before it. -/
def predicted (P Pt selection : Nat) (isDifferential : Bool) (at_ : Nat → Nat → Int) (first x y : Nat) : Int :=
  if isDifferential then 0
  else if y = first then if x = 0 then 2 ^ (P - Pt - 1) else at_ (x - 1) y
  else if x = 0 then at_ x (y - 1)
  else (prediction selection (at_ (x - 1) y) (at_ x (y - 1)) (at_ (x - 1) (y - 1))).getD 0

/-- In which line of a component the restart interval of a scan begins: the first of the row of its first unit. -/
def firstLine (scan : Scan) (component : Nat) : Nat := scan.first / scan.order.across * (scan.order.factors.getD component (1, 1)).2

/-- A difference (§H.2.2), with the statistics that the ones to the left and above it say (§H.1.2.3.1): they are 0 where there is none. -/
def difference (n : Now) (member first : Nat) : M Int := do
  let Td := n.part.Td
  if n.frame.coding.isArithmetic then
    let m ← get
    let c := n.component
    let before (x y : Nat) : Int := (m.differences.getD member #[]).getD (y * c.across + x) 0
    let Da := if n.unit.x = 0 then 0 else before (n.unit.x - 1) n.unit.y
    let Db := if n.unit.y ≤ first then 0 else before n.unit.x (n.unit.y - 1)
    useContexts .lossless 0 Td (losslessModel (← conditionsAt Td) Da Db)
    Decode_DC_DIFF
    let value ← ask (·.DIFF)
    modify fun m => { m with differences := m.differences.modify member (·.setIfInBounds n.index value) }
    return value
  else decodeDifference Td

/-- A sample: the difference is added to its prediction, modulo 2¹⁶ (§H.1.2.1, §H.2.2). What is stored is what comes before the point transform is undone. -/
def sample (n : Now) (member : Nat) : M Unit := do
  let first := firstLine n.scan n.unit.component
  let value ← difference n member first
  modify fun m =>
    let all := m.values.getD member #[]
    let at_ (x y : Nat) : Int := all.getD (y * n.component.across + x) 0
    let h := n.scan.header
    let Px := predicted n.frame.header.P h.Al h.Ss n.frame.coding.isDifferential at_ first n.unit.x n.unit.y
    { m with values := m.values.modify member (·.setIfInBounds n.index (modulo (Px + value))) }

end Lossless

/-! ## A unit of any process -/

/-- The N-th unit of the minimum coded unit at which the scan is. -/
def decodeUnit : M Unit := do
  let n ← now (← ask (·.N))
  let member := n.scan.members.getD n.unit.component 0
  match n.frame.coding.process with
  | .lossless => Lossless.sample n member
  | process =>
    let m ← get
    registers fun r => { r with ZZ := numbersOf m member 64 n.index }
    if process = .progressive then Progressive.block n else Sequential.block n
    store member 64 n.index (← ask (·.ZZ))

end Images.Jpeg
