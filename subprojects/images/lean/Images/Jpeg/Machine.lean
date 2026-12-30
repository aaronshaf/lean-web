import Images.Gen.Jpeg.Contexts
import Images.Gen.Jpeg.Marker
import Images.Gen.Jpeg.Registers
import Images.Gen.Jpeg.Tables
import Images.Jpeg.State

/-!
# What the flow charts of T.81 run on

ITU-T T.81 says what its coders do in flow charts, and `Images.Gen.Jpeg.Charts` has each of them as a function, made from the figure. They share their variables,
as in the text: the registers of `Images.Gen.Jpeg.Registers`. Here is what the charts take for granted: how one goes from box to box, the operations on
numbers (§3.2), the byte that a pointer points to, bits that are read and written, and the tables.

Nothing goes on with a number that nobody has set: a run ends with the name of the list and the place that was asked for.
-/

namespace Images.Jpeg

open Images.Gen.Jpeg

/-- What says which context a decision has (tables F.4, F.5, G.2 and H.3): `Context → Option Int`, by the registers. -/
abbrev Model := Registers → Context → Option Int

/-- What there is beside the registers. -/
structure Machine where
  r : Registers := {}
  /-- The bytes that are read, or those that are written. -/
  data : ByteArray := .empty
  /-- The byte that the decoder of Huffman codes reads next. -/
  next : Nat := 0
  /-- The bits behind the last whole byte that was written, how many there are, and those that wait to be written (§G.1.2.3). -/
  open_ : Nat := 0
  openCount : Nat := 0
  buffered : Array Bool := #[]
  /-- Which contexts the decisions have, from which place on in the lists. -/
  model : Model := fun _ _ => none
  area : Nat := 0
  /-- The numbers of each component of the frame, unit after unit, row by row. -/
  values : Array (Array Int) := #[]
  /-- In a lossless scan with arithmetic coding, the differences of each component (§H.1.2.3.1). -/
  differences : Array (Array Int) := #[]
  /-- What a decoder and an encoder remember. -/
  d : Decoding := {}
  e : Encoding := {}
deriving Inhabited

/-- What a chart does: from the numbers as they are, to a value and the numbers behind it. -/
abbrev M := EStateM Stop Machine

/-! ## From box to box -/

/-- What stands at the end of a box. -/
inductive Next (α : Type) where
  | goto (box : Nat)
  | done (value : α)

@[inline] def goto {α : Type} (box : Nat) : M (Next α) := pure (.goto box)
@[inline] def done {α : Type} (value : α) : M (Next α) := pure (.done value)
@[inline] def nowhere {α : Type} : M α := throw .nowhere

/-- A chart, from its first box on. -/
@[specialize] def chart {α : Type} (first : Nat) (box : Nat → M (Next α)) : M α := run (2 ^ 32) first
where
  @[specialize] run : (more box : Nat) → M α
    | 0, _ => throw .endless
    | more + 1, at_ => do match ← box at_ with
      | .goto next => run more next
      | .done value => pure value

/-! ## Registers and lists -/

@[inline] def registers (change : Registers → Registers) : M Unit := modify fun m => { m with r := change m.r }

@[inline] def ask {α : Type} (of : Registers → α) : M α := do return of (← get).r

/-- The number of a list at an index. -/
@[inline] def look (name : String) (list : Registers → Array (Option Int)) (index : Int) : M Int := do
  match index with
  | .ofNat i => match (list (← get).r)[i]? with
    | some (some value) => pure value
    | _ => throw (.nothing name index)
  | _ => throw (.nothing name index)

/-- Set a number of a list. Each has as many places as the text says, and there is none behind these. -/
@[inline] def keep (name : String) (list : Registers → Numbers) (index : Int) (change : Registers → (Numbers → Int → Numbers) → Registers) : M Unit := fun m =>
  match index with
  | .ofNat i =>
    if i < (list m.r).size then .ok () { m with r := change m.r fun list value => list.setIfInBounds i (some value) } else .error (.nothing name index) m
  | _ => .error (.nothing name index) m

/-- `ZZ(1,...,63) = 0`: a list with one number at all of these places. -/
def _root_.Array.fill (list : Array (Option Int)) (first last value : Int) : Array (Option Int) :=
  (List.range (last - first + 1).toNat).foldl (fun list i => list.setIfInBounds (first.toNat + i) (some value)) list

/-! ## Operations (§3.2) -/

/-- The shift to the left, of a number below 0 too: the sign stays. -/
@[inline] def SLL (a b : Int) : Int := a * 2 ^ b.toNat

@[inline] def SRL (a b : Int) : Int := a / 2 ^ b.toNat

/-- `AND`, of numbers that are not below 0. -/
@[inline] def both (a b : Int) : Int := Int.ofNat (a.toNat &&& b.toNat)

/-- `OR`, of numbers that are not below 0. -/
@[inline] def either (a b : Int) : Int := Int.ofNat (a.toNat ||| b.toNat)

@[inline] def power (a b : Int) : Int := a ^ b.toNat

/-- The magnitude of a number. -/
@[inline] def size (a : Int) : Int := a.natAbs

/-! ## The arithmetic coder (annex D) -/

/-- `B` is the byte that BP points to (§D.1.6). -/
def B.now : M Int := fun m =>
  if h : 0 ≤ m.r.BP ∧ m.r.BP.toNat < m.data.size then .ok m.data[m.r.BP.toNat].toNat m else .error .input m

/-- Of a number that is larger, only the lowest 8 bits are left: the carry is ignored (§D.1.6). -/
def B.put (value : Int) : M Unit := fun m =>
  let i := m.r.BP.toNat
  if h : i < m.data.size then .ok () { m with data := m.data.set i (value % 256).toNat.toUInt8 h }
  else if i = m.data.size then .ok () { m with data := m.data.push (value % 256).toNat.toUInt8 }
  else .error .input m

/-- `Cx` is the upper half of C, which has 32 bits (§D.2.3). -/
def Cx.now : M Int := ask fun r => r.C / 2 ^ 16

def Cx.put (value : Int) : M Unit := registers fun r => { r with C := value % 2 ^ 16 * 2 ^ 16 + r.C % 2 ^ 16 }

/-- A line of table D.3, or the one behind them: an estimate that no decision changes, as signs have it (§F.1.4.4.2). -/
def state (index : Int) : M State := match index with
  | .ofNat i => match states[i]? with
    | some state => pure state
    | none => if i = states.size then pure { states[0]! with nextLps := i, nextMps := i, switchMps := 0 } else throw (.nothing "table D.3" index)
  | _ => throw (.nothing "table D.3" index)

def Qe_Value (index : Int) : M Int := do return (← state index).qe
def Next_Index_LPS (index : Int) : M Int := do return (← state index).nextLps
def Next_Index_MPS (index : Int) : M Int := do return (← state index).nextMps
def Switch_MPS (index : Int) : M Int := do return (← state index).switchMps

/-- Each context has 0 as its more probable symbol, and the first line of the table (§D.1.7). The last one has the estimate that stays. -/
def Initialize_statistics_areas : M Unit := do
  let count ← ask (·.Index.size)
  let first ← Qe_Value 0
  let lines := (List.range count).map fun i => some (if i + 1 = count then (states.size : Int) else 0)
  registers fun r => { r with Index := lines.toArray, MPS := .replicate count (some 0), Qe := .replicate count (some first) }

/-- Take the number of lines from the DNL segment whose marker ends here. Whoever reads the end of the scan reads that segment again. -/
def takeLines (m : Machine) (i : Nat) : Machine := match m.data[i + 3]?, m.data[i + 4]? with
  | some high, some low => { m with d := m.d.withLines (high.toNat * 256 + low.toNat) }
  | _, _ => m

/-- Whether the frame has no number of lines yet, so that nobody knows which row is the last one. -/
def isOpen (m : Machine) : Bool := match m.d.frame with
  | some frame => frame.lines = 0
  | none => false

/-- A decoder reads ahead, and what is left of the scan is decoded with zeros behind the data (§D.1.8, §D.2.6). A DNL marker says how much that is (§F.2.2.5), and a restart marker that it is the rest of the
interval. Behind any other one nobody would know where to end. -/
def Interpret_marker : M Unit := fun m =>
  let i := m.r.BP.toNat
  let code := (m.data[i]?).getD 0
  if !isOpen m then .ok () m
  else match Marker.of? code with
    | some .dnl => .ok () (takeLines m i)
    | some (.rst _) => .ok () m
    | _ => .error (.marker code) m

/-- The place of a context in the lists. One without an index has the last place there, and an index below 0 is that of a coefficient that is none of the band. -/
def context (c : Context) : M Int := fun m => match m.model m.r c with
  | some i => if i < 0 then .error (.nothing "ZZ" m.r.K) m else .ok (m.area + i) m
  | none => .ok (m.r.Index.size - 1) m

/-- The one whose estimate stays at 0.5 (§F.1.4.4.2, §G.1.3.1). -/
def stays : M Int := ask fun r => r.Index.size - 1

def SE : M Int := context .SE
def S0 : M Int := context .S0
def SS : M Int := context .SS
def SP : M Int := context .SP
def SN : M Int := context .SN
def SC : M Int := context .SC
def X1 : M Int := context .X1
def X2 : M Int := context .X2

/-! ## Huffman codes (annexes F and G) -/

/-- How many bits it takes to say which number of its category one is (tables F.1, F.2, F.6, F.7, H.2 and J.2). -/
def CSIZE (value : Int) : M Int := pure (if value = 0 then 0 else value.natAbs.log2 + 1)

/-! ## A table of codes from how often each value comes (§K.2) -/

/-- The symbol that comes least often of those that come at all, and of several the largest, but not this one; -1 when there is none. -/
def leastFrequent (FREQ : Numbers) (without : Int) : Int :=
  let least := (List.range FREQ.size).foldl (init := none) fun (best : Option (Int × Nat)) i => match FREQ.getD i none with
    | some count =>
      if count ≤ 0 || (i : Int) = without then best
      else match best with
        | some (other, _) => if count ≤ other then some (count, i) else best
        | none => some (count, i)
    | none => best
  match least with
    | some (_, i) => i
    | none => -1

def Least_frequent : M Int := do return leastFrequent (← ask (·.FREQ)) (-1)
def Next_least_frequent : M Int := do return leastFrequent (← ask (·.FREQ)) (← ask (·.V1))

/-! ## More of Huffman coding -/

/-- How many bits stand behind the code of a run of blocks (table G.1). -/
def EOBSIZE (run : Int) : M Int := pure run.toNat.log2

/-- Write a bit. A byte X'FF' has a zero behind it (§F.1.2.3). -/
def appendBit (m : Machine) (bit : Bool) : Machine :=
  let all := 2 * m.open_ + bit.toNat
  if m.openCount < 7 then { m with open_ := all, openCount := m.openCount + 1 }
  else
    let data := m.data.push all.toUInt8
    { m with open_ := 0, openCount := 0, data := if all = 0xFF then data.push 0 else data }

/-- Write the lowest bits of a number, the highest of these first (§C.3). -/
def Append (value count : Int) : M Unit := fun m =>
  let own := (value % 2 ^ count.toNat).toNat
  .ok () ((List.range count.toNat).foldl (fun m i => appendBit m (own.testBit (count.toNat - 1 - i))) m)

/-- A bit that is written behind the next code (§G.1.2.3). -/
def Buffer_a_bit (bit : Int) : M Unit := modify fun m => { m with buffered := m.buffered.push (bit = 1) }

/-- Write the first bits of those that wait. -/
def appendBuffered (count : Int) : M Unit := modify fun m =>
  { (m.buffered.extract 0 count.toNat).foldl appendBit m with buffered := m.buffered.extract count.toNat m.buffered.size }

def Append_BE_buffered_bits : M Unit := do appendBuffered (← ask (·.BE))
def Append_BR_buffered_bits : M Unit := do appendBuffered (← ask (·.BR))

/-- The next byte of a segment (§F.2.2.5). -/
def NEXTBYTE : M Int := fun m =>
  if h : m.next < m.data.size then .ok m.data[m.next].toNat { m with next := m.next + 1 } else .error .input m

def DNL : M Int := pure Marker.dnl.byte.toNat

/-- The number of lines comes from the segment behind the marker. -/
def Process_DNL_marker : M Unit := modify fun m => if isOpen m then takeLines m (m.next - 1) else m

def Terminate_scan : M Unit := throw .lines

/-- Another marker is none that can be here. The next byte is that behind it. -/
def Found_marker : M Unit := do throw (.marker (← ask (·.B2)).toNat.toUInt8)

end Images.Jpeg
