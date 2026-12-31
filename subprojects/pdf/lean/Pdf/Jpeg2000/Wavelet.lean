import Pdf.Jpeg2000.Grid

/-!
# The wavelet transforms (ITU-T T.800, annex F)

An image is halved again and again, each time into a smaller image and three sub-bands that have what is missing for the larger one. Going back, the
four are put between each other, and each row and then each column is filtered. Between them the filters have no more than a sum of two neighbors at a
time (F.3.8). The 5-3 filter does it with whole numbers and undoes exactly what was done. The 9-7 filter does it with real ones, for which the text
wants no precision; here they are binary64.
-/

namespace Pdf.Jpeg2000

/-- Values that are read and written one by one: whole numbers in an array, and real ones in one of their own. -/
class Store (S : Type) (α : outParam Type) where
  new : Nat → S
  get : S → Nat → α
  set : S → Nat → α → S

instance : Store (Array Int) Int where
  new := (.replicate · 0)
  get all i := all[i]?.getD 0
  set all i value := all.setIfInBounds i value

instance : Store FloatArray Float where
  new count := ⟨.replicate count 0⟩
  get all i := if inside : i < all.size then all.get i inside else 0
  set all i value := if inside : i < all.size then all.set i value inside else all

/-- Add to every second value of a line, from the place `first` on, what its two neighbors give. -/
@[inline] def lift {S α : Type} [Store S α] (line : S) (first count : Nat) (of : (own before behind : α) → α) : S :=
  count.fold (init := line) fun k _ line =>
    let p := first + 2 * k
    Store.set line p (of (Store.get line p) (Store.get line (p - 1)) (Store.get line (p + 1)))

/-! ## One line (F.3.6 to F.3.8)

A line begins at the place `i0` of its grid, and whether that is even says which of its values are of the smaller image. It goes on at both ends as if it
stood before a mirror there, by as many values as the tables say. The value for `2⌊i0/2⌋` always comes to stand at one place then: at 1 for the 5-3
filter, and at 3 for the 9-7 filter. -/

/-- The parameters of the 9-7 filter (table F.4). -/
def ofParts (value : Int) : Float := Float.ofInt value / 1e15
def alpha : Float := ofParts Gen.alpha
def beta : Float := ofParts Gen.beta
def gamma : Float := ofParts Gen.gamma
def delta : Float := ofParts Gen.delta
def scale : Float := ofParts Gen.K
def unscale : Float := 1 / scale

/-- `PSE_O` (F-4), as the place in a line of `count` values for one that is `i` places behind its first value. -/
def mirrored (count : Nat) (i : Int) : Nat :=
  let period : Int := 2 * (count - 1)
  (min (i % period) (period - i % period)).toNat

/-- By how many values a line goes on at its ends (tables F.2 and F.3, or F.8 and F.9). -/
def extensionOf (tables : ((Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat))) (isReversible : Bool) (i0 i1 : Nat) : Nat × Nat :=
  let of (row : (Nat × Nat) × (Nat × Nat)) (i : Nat) : Nat :=
    let own := if i % 2 = 0 then row.1 else row.2
    if isReversible then own.1 else own.2
  (of tables.1 i0, of tables.2 i1)

/-- `1D_FILTR` for the 5-3 filter (F-5, F-6), where `pairs` is `⌊i1/2⌋ - ⌊i0/2⌋`. -/
def unfilter53 (pairs : Nat) (line : Array Int) : Array Int :=
  let line := lift line 1 (pairs + 1) fun own before behind => own - (before + behind + 2) / 4
  lift line 2 pairs fun own before behind => own + (before + behind) / 2

/-- `1D_FILTR` for the 9-7 filter: the six steps of F-7. -/
def unfilter97 (pairs : Nat) (line : FloatArray) : FloatArray :=
  let line := lift line 1 (pairs + 3) fun own _ _ => scale * own
  let line := lift line 0 (pairs + 4) fun own _ _ => unscale * own
  let line := lift line 1 (pairs + 3) fun own before behind => own - delta * (before + behind)
  let line := lift line 2 (pairs + 2) fun own before behind => own - gamma * (before + behind)
  let line := lift line 3 (pairs + 1) fun own before behind => own - beta * (before + behind)
  lift line 4 pairs fun own before behind => own - alpha * (before + behind)

/-- What there is for one kind of values: what is done with a line, how far it has to go on for that, and what becomes of a value that is alone in its
line and stands at an odd place (F.3.6, F.4.6). -/
structure Filter (S α : Type) where
  extension : (i0 i1 : Nat) → Nat × Nat
  /-- For a line from `i0` on and in front of `i1`. -/
  apply : (i0 i1 : Nat) → S → S
  alone : α → α

def inverse53 : Filter (Array Int) Int := ⟨extensionOf Gen.inverseExtension true, fun i0 i1 => unfilter53 (i1 / 2 - i0 / 2), (· / 2)⟩
def inverse97 : Filter FloatArray Float := ⟨extensionOf Gen.inverseExtension false, fun i0 i1 => unfilter97 (i1 / 2 - i0 / 2), (· / 2)⟩

/-- `1D_SR` (Figure F.14), or `1D_SD` (Figure F.30), for a line in a plane: `count` values from the place `first` on, each `step` behind the one before
it. `line` is room for it. -/
@[inline] def throughLine {S α : Type} [Store S α] (filter : Filter S α) (i0 count first step : Nat) (state : S × S) : S × S :=
  let (plane, line) := state
  if count = 1 then (if i0 % 2 = 0 then plane else Store.set plane first (filter.alone (Store.get plane first)), line)
  else
    let i1 := i0 + count
    let (left, right) := filter.extension i0 i1
    let line := count.fold (init := line) fun k _ line => Store.set line (left + k) (Store.get plane (first + k * step))
    let line := left.fold (init := line) fun k _ line =>
      Store.set line k (Store.get line (left + mirrored count ((k : Int) - left)))
    let line := right.fold (init := line) fun k _ line =>
      Store.set line (left + count + k) (Store.get line (left + mirrored count (count + k)))
    let line := filter.apply i0 i1 line
    (count.fold (init := plane) fun k _ plane => Store.set plane (first + k * step) (Store.get line (left + k)), line)

/-! ## A whole plane (F.3.2 to F.3.5) -/

/-- `HOR_SR` (Figure F.10): every row of what an area has. -/
@[inline] def throughRows {S α : Type} [Store S α] (filter : Filter S α) (area : Area) (state : S × S) : S × S :=
  area.height.fold (init := state) fun y _ state => throughLine filter area.x0 area.width (y * area.width) 1 state

/-- `VER_SR` (Figure F.12): every column. -/
@[inline] def throughColumns {S α : Type} [Store S α] (filter : Filter S α) (area : Area) (state : S × S) : S × S :=
  area.width.fold (init := state) fun x _ state => throughLine filter area.y0 area.height x area.width state

/-- Room for the longest line of an area, with what it goes on by. -/
def roomFor (area : Area) : Nat := max area.width area.height + 16

/-- Where the coefficient `(u, v)` of a kind of sub-band stands among those of all four (Figure F.8), in the rows of the level's area. -/
@[inline] def placeOf (area : Area) (offset : Nat × Nat) (u v : Nat) : Nat :=
  (2 * v + offset.2 - area.y0) * area.width + (2 * u + offset.1 - area.x0)

/-- Put the smaller image between the coefficients of its level (`2D_INTERLEAVE`, Figure F.8), where those of the other three are already. -/
@[inline] def interleaved {S α : Type} [Store S α] (area smaller : Area) (plane image : S) : S :=
  smaller.height.fold (init := plane) fun y _ plane =>
    smaller.width.fold (init := plane) fun x _ plane =>
      Store.set plane (placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y)) (Store.get image (y * smaller.width + x))

/-- `IDWT` (Figures F.3 and F.6): from the lowest level on, the image that all levels so far give, with the area of each and its coefficients. -/
@[specialize] def reconstructed {S α : Type} [Store S α] (filter : Filter S α) : List (Area × S) → Area × S
  | [] => (default, Store.new 0)
  | first :: rest => rest.foldl (init := first) fun (smaller, image) (area, plane) =>
    let state := throughRows filter area (interleaved area smaller plane image, Store.new (roomFor area))
    (area, (throughColumns filter area state).1)

/-! ## The other way (F.4) -/

/-- `1D_FILTD` for the 5-3 filter (F-9, F-10), where `pairs` is `⌈i1/2⌉ - ⌈i0/2⌉`. The value for `2⌈i0/2⌉` stands at 2. -/
def filter53 (pairs : Nat) (line : Array Int) : Array Int :=
  let line := lift line 1 (pairs + 1) fun own before behind => own - (before + behind) / 2
  lift line 2 pairs fun own before behind => own + (before + behind + 2) / 4

/-- `1D_FILTD` for the 9-7 filter: the six steps of F-11. The value for `2⌈i0/2⌉` stands at 4. -/
def filter97 (pairs : Nat) (line : FloatArray) : FloatArray :=
  let line := lift line 1 (pairs + 3) fun own before behind => own + alpha * (before + behind)
  let line := lift line 2 (pairs + 2) fun own before behind => own + beta * (before + behind)
  let line := lift line 3 (pairs + 1) fun own before behind => own + gamma * (before + behind)
  let line := lift line 4 pairs fun own before behind => own + delta * (before + behind)
  let line := lift line 3 (pairs + 1) fun own _ _ => scale * own
  lift line 4 pairs fun own _ _ => unscale * own

def forward53 : Filter (Array Int) Int :=
  ⟨extensionOf Gen.forwardExtension true, fun i0 i1 => filter53 (overUp i1 2 - overUp i0 2), (2 * ·)⟩
def forward97 : Filter FloatArray Float :=
  ⟨extensionOf Gen.forwardExtension false, fun i0 i1 => filter97 (overUp i1 2 - overUp i0 2), (2 * ·)⟩

end Pdf.Jpeg2000
