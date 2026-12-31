import Pdf.Jpeg2000.Write
import Pdf.Run.Streams

/-!
# Codestreams of JPEG 2000 that nobody wrote (spec 070 FR7, FR21)

`pdf/jpx` gives them to the decoder that browsers have. A number makes one: how large it is, its tiles, components and precincts, and every way of coding,
as `Pdf.Jpeg2000.Encode` writes them.
-/

namespace Pdf.Run.Codestreams

open Jpeg2000 Jpeg2000.Encode
open Streams (Chance pick isYes picture)
open Protocol (Json)

def maybe {α : Type} (own : α) (other : Chance α) : Chance α := do if ← isYes then return own else other

/-- One of some things. -/
def oneOf {α : Type} [Inhabited α] (all : List α) : Chance α := return all[← pick all.length]?.getD default

def blockStyle : Chance BlockStyle := do
  if (← pick 4) = 0 then return {}
  return {
    bypasses := ← isYes, resets := ← isYes, terminates := ← isYes, isCausal := ← isYes, isPredictable := ← isYes, hasSymbols := ← isYes }

/-- Sizes of precincts, which can be small. -/
def precincts (levels : Nat) : Chance (List (Nat × Nat)) :=
  (List.range (levels + 1)).mapM fun r => do
    let least := if r = 0 then 0 else 1
    let of : Chance Nat := return max least (← oneOf [15, 7, 6, 5, 4, 3, 2, 1, 0])
    return (← of, ← of)

def coding (isReversible : Bool) : Chance Coding := do
  let levels ← oneOf [0, 1, 1, 2, 2, 3, 4, 5]
  let xcb := 2 + (← pick 5)
  let ycb := 2 + (← pick 5)
  let precincts ← if ← isYes then some <$> precincts levels else pure none
  return { levels, xcb, ycb, style := ← blockStyle, isReversible, precincts }

/-- What holds for the sub-bands of a component: enough bit-planes for everything that the transform can give (E-10), and one more for the transform of
components. With a region the steps are fine, for how a coefficient of it stands in its step is left to each decoder (E.1.1.2). -/
def quantization (own : Coding) (bits : Nat) (isFine : Bool) : Chance Quantization := do
  let guardBits := 2 + (← pick 3)
  let gains := gainOf .LL :: ((List.range own.levels).flatMap fun _ => [gainOf .HL, gainOf .LH, gainOf .HH])
  if own.isReversible then return { guardBits, steps := .none (gains.map (bits + 1 + ·)).toArray }
  let fine := (← pick 6) + if isFine then 5 else 0
  if (← pick 3) = 0 then return { guardBits, steps := .derived (bits + fine + own.levels) (← pick 2048) }
  return { guardBits, steps := .expounded (← gains.mapM fun gain => return (bits + gain + fine, ← pick 2048)).toArray }

/-- Orders one after the other that name every packet in the end. -/
def changes (components layers : Nat) : Chance (List Change) := do
  let order : Chance Progression := oneOf [.LRCP, .RLCP, .RPCL, .PCRL, .CPRL]
  let some_ ← (List.range (← pick 3)).mapM fun _ => do
    let firstLevel ← pick 3
    let firstComponent ← pick components
    return {
      firstLevel, firstComponent, lastLayer := 1 + (← pick layers), lastLevel := firstLevel + 1 + (← pick 3)
      lastComponent := firstComponent + 1 + (← pick (components - firstComponent)), progression := ← order : Change }
  return some_ ++ [{ firstLevel := 0, firstComponent := 0, lastLayer := layers, lastLevel := 33, lastComponent := components, progression := ← order }]

structure Made where
  plan : Plan
  planes : Array (Array Int)

/-- Everything of a codestream. The components are smooth, or without any order, or have only a few values. -/
def made : Chance Made := do
  let count ← oneOf [1, 1, 2, 3, 3, 4]
  let isTransformed := 3 ≤ count && (← isYes)
  let isReversible ← isYes
  let base : Component := { bits := ← oneOf [8, 8, 8, 1, 4, 12, 16], isSigned := (← pick 4) = 0, dx := 1, dy := 1 }
  let components ← (List.range count).mapM fun i => do
    if isTransformed && i < 3 then return base
    return { bits := ← oneOf [base.bits, 8, 5], isSigned := (← pick 4) = 0, dx := ← oneOf [1, 1, 2, 4], dy := ← oneOf [1, 1, 2, 4] : Component }
  let (xo, yo) := (← maybe 0 (pick 30), ← maybe 0 (pick 30))
  let (wide, high) := (1 + (← pick (← oneOf [8, 40, 90])), 1 + (← pick (← oneOf [8, 40, 90])))
  let (xto, yto) := (← maybe 0 (pick (xo + 1)), ← maybe 0 (pick (yo + 1)))
  let areTiles ← isYes
  let (tileWide, tileHigh) := (20 + (← pick 50), 20 + (← pick 50))
  let size : Size := {
    x := xo + wide, y := yo + high, xo, yo, xto, yto, components := components.toArray
    xt := if areTiles then max (xo - xto + 1) tileWide else xo + wide - xto
    yt := if areTiles then max (yo - yto + 1) tileHigh else yo + high - yto }
  let own ← coding isReversible
  let layers ← oneOf [1, 1, 2, 3, 5]
  let style : Style := {
    marksPackets := ← isYes, marksHeaders := ← isYes, progression := ← oneOf [.LRCP, .RLCP, .RPCL, .PCRL, .CPRL], layers, isTransformed, coding := own }
  -- Components apart can be coded otherwise.
  let others := (List.range count).filter fun i => !isTransformed || 3 ≤ i
  let codings ← others.filterMapM fun i => do if ← isYes then return some (i, ← coding (← isYes)) else return none
  let codingAt (i : Nat) : Coding := (codings.lookup i).getD own
  let areRegions : List Bool ← (List.range count).mapM fun _ => return (← pick 4) == 0
  let common ← quantization own ((components.map (·.bits)).foldl max 1) (areRegions.any id)
  let quantizations ← (List.range count).filterMapM fun i => do
    let coding := codingAt i
    let isOwn := (codings.lookup i).isSome || (← pick 3) = 0
    if isOwn then return some (i, ← quantization coding ((components[i]?.map (·.bits)).getD 8) (areRegions[i]?.getD false)) else return none
  let regions ← (List.range count).filterMapM fun i => do
    if !(areRegions[i]?.getD false) then return none
    let steps := ((quantizations.lookup i).getD common)
    let most := match steps.steps with
      | .none all => all.foldl max 0
      | .derived exponent _ => exponent
      | .expounded all => all.foldl (init := 0) fun most own => max most own.1
    return some (i, planesOf steps most + (← pick 3))
  let cut ← pick 1000
  let layerEnd : Nat → Nat → Nat → Nat := fun block layer passes =>
    if layer + 1 = layers then passes else passes * (layer + 1) * (block * 7 % 11 + cut % 5) / (layers * 11)
  let size := size
  let plan : Plan := {
    size, style, codings, quantization := common, quantizations, regions, layerEnd
    changes := ← if (← pick 3) = 0 then some <$> changes count layers else pure none
    isSaidByTiles := (← pick 3) = 0, spellsEmpty := ← isYes, packetsInPart := ← oneOf [2 ^ 32, 1, 3, 10], headersIn := ← oneOf [0, 0, 0, 1, 2]
    saysParts := ← isYes, saysPackets := ← isYes }
  let planes ← (components.zipIdx).mapM fun (component, c) => do
    let area := size.ofComponent component
    let seed ← pick (2 ^ 31)
    let kind ← pick 4
    let range := 2 ^ component.bits
    let least : Int := if component.isSigned then -(2 ^ (component.bits - 1) : Nat) else 0
    return (Array.range (area.width * area.height)).map fun i =>
      let (x, y) := (i % area.width, i / area.width)
      let noise := ((i + 1) * (seed + 7919 * c + 1) * 2654435761 % 2 ^ 32) / 2 ^ 11
      let value : Nat := match kind with
        | 0 => noise % range
        | 1 => (x * range / 90 + y * range / 120 + noise % 3) % range
        | 2 => if noise % 17 = 0 then range - 1 else 0
        | _ => (range / 2 + (x / 7 + y / 9) % 3 * (range / 8) + noise % 2) % range
      least + (value : Int)
  return { plan, planes := planes.toArray }

/-- What is in a codestream, by the words that a comparison counts. -/
def kindsOf (plan : Plan) : List String :=
  let codings := plan.style.coding :: plan.codings.map (·.2)
  let has (what : String) (is : Bool) : List String := if is then [what] else []
  has "9-7" (codings.any (!·.isReversible)) ++ has "5-3" (codings.any (·.isReversible)) ++ has "tiles" (1 < plan.size.tilesWide * plan.size.tilesHigh) ++
    has "layers" (1 < plan.style.layers) ++ has "precincts" (codings.any (·.precincts.isSome)) ++ has "transform" plan.style.isTransformed ++
    has "region" (plan.regions ≠ []) ++ has "bypass" (codings.any (·.style.bypasses)) ++ has "changes" plan.changes.isSome

/-- What T.800 allows and OpenJPEG refuses or decodes otherwise, so far as it is in a codestream (`docs/disagreements.md`): a component that has no samples in
a tile, raw passes in a component with a region, whose bit-planes it counts without those of the region (D.6), more
bit-planes than 30, with those of a region, a second tile-part that begins to number its packet headers again (A.7.5), a tile without data where its headers
stand apart, and packet headers in the main
header where a tile has parts behind those of another one (A.7.4). -/
def refusedBy (plan : Plan) (data : ByteArray) : List String :=
  let size := plan.size
  let has (what : String) (is : Bool) : List String := if is then [what] else []
  let count := size.components.size
  let planes (i : Nat) : Nat :=
    let steps := (plan.quantizations.lookup i).getD plan.quantization
    let most := match steps.steps with
      | .none all => all.foldl max 0
      | .derived exponent _ => exponent
      | .expounded all => all.foldl (init := 0) fun most own => max most own.1
    planesOf steps most + (plan.regions.lookup i).getD 0
  let areParts := plan.packetsInPart < 2 ^ 32
  let parts := match readCodestream { data, stop := data.size } with | .ok (own, _) => own.parts | .error _ => []
  let hasData (t : Nat) : Bool := parts.any fun part => part.tile = t && 0 < part.data.size
  let isEmpty (tile : Area) (own : Component) : Bool := (tile.over own.dx own.dy).isEmpty
  let codingOf (i : Nat) : Coding := (plan.codings.lookup i).getD plan.style.coding
  has "a component without samples" ((List.range (size.tilesWide * size.tilesHigh)).any fun t => size.components.any (isEmpty (size.tile t))) ++
    has "bypass with a region" (plan.regions.any fun (i, _) => (codingOf i).style.bypasses) ++
    has "a transformed tile of one sample" (plan.style.isTransformed && (List.range (size.tilesWide * size.tilesHigh)).any fun t =>
      let area := (size.tile t).over 1 1
      area.width * area.height = 1) ++
    has "headers without data" (plan.headersIn ≠ 0 && (List.range (size.tilesWide * size.tilesHigh)).any (!hasData ·)) ++
    has "too many bit-planes" ((List.range count).any fun i => 30 < planes i) ++ has "PPT in parts" (plan.headersIn = 1 && areParts) ++
    has "PPM in parts" (plan.headersIn = 2 && areParts && 1 < size.tilesWide * size.tilesHigh)

def stream (seed : Nat) : Made × ByteArray :=
  let (own, _) := made.run (UInt64.ofNat (seed * 7919 + 13))
  (own, codestream own.plan own.planes)

/-- How far a decoded picture is from what was written: whether each component is the same, and the largest distance. -/
def compared (own : Made) (picture : Picture) : List (Bool × Nat) :=
  picture.planes.toList.zipIdx.map fun (plane, c) =>
    let values := own.planes[c]?.getD #[]
    let far := (List.range plane.values.size).foldl (init := 0) fun most i => max most (plane.values[i]?.getD 0 - values[i]?.getD 0).natAbs
    (plane.values = values, far)

end Pdf.Run.Codestreams
