import Pdf.Graphics.Inks

/-!
# The color of a page at a point (ISO 32000-2, 11.6, 11.7 and 10.7.4)

Every object of a page says at each point which color, shape and opacity it has (11.6.4.2, 0x680db4b3), and the groups that it is in say how
these come together. A screen has no inks, so an ink with a name is a color of its other space there (11.7.3: 0x54acb9c0, 0xc56ecf07,
0xa71d1142, 0xbbaf413a; 8.6.6.4: 0xc9e66651, 0x1d3c7850).
-/

namespace Pdf

open Raster (Point Transform FillRule)

/-- What a page is painted for. -/
structure Target where
  device : Device
  place : Place
  limits : Limits := {}
  /-- How many pixels wide and high an area of the device is that a point stands for: 1. -/
  pixel : Rat := 1

/-- What a conversion of colors depends on (11.7.5.3: 0x5ce24210, 0xdc015d43, 0x72bc0c4c, 0xcb6cbe7c; 11.4.5, 0xe96d364f; 11.6.6,
0xdbcb011f). -/
def LayerLook.conversion (look : LayerLook) : ConversionState :=
  { intent := look.intent, blackPoint := blackPointCompensation look.blackPoint look.intent
    blackGeneration := look.blackTone, undercolorRemoval := look.undercolorTone }

/-! ## What an object has at a point -/

/-- The color, the shape and the opacity that an object has at a point. -/
structure Sample where
  space : ColorSpace
  color : List Rat
  /-- The color is one of the group already, with the inks of the device: that of a pattern. -/
  mixed : Bool := false
  shape : Rat := 1
  alpha : Rat := 1

namespace Render

/-- Whether a path has a point, where a subpath of nothing but one place has its pixel (8.5.3.3.1, 0x7352efc7). -/
def pathHas (rule : FillRule) (path : Raster.Path) (p : Point) : Bool :=
  let isPoint (contour : Raster.Contour) : Bool := contour.segments.all fun segment => segment.stop == contour.start
  Raster.inside rule (path.flatten 6) p || path.any fun contour => isPoint contour && contour.start.x.floor == p.x.floor
      && contour.start.y.floor == p.y.floor

/-- How much of a stroke is adjusted (10.7.5: 0x8a74c705, 0xb4478d60, 0x39a52f62, 0x725cbac1): with it a line is as wide as the nearest
whole number of pixels, and never less than one. Its place on the grid of pixels is left to whoever draws (`docs/open-points.md`). -/
def adjustedPen (look : LayerLook) (pen : Pen) (matrix : Transform) : Pen :=
  if !look.adjustsStrokes then pen
  else
    let area := matrix.a * matrix.d - matrix.b * matrix.c
    let scale := Function.root (if area < 0 then -area else area)
    if scale = 0 then pen else { pen with width := max 1 (pen.width * scale + 1 / 2).floor / scale }

/-- The sample of an object at a point of the device, or nothing where it does not reach (11.6.4.2: 0xd9f53942, 0x7ab5619d, 0x9aabe40e,
0xbff75654; 8.5.4, 0xbd1e0828; 11.6.2). `source` has the color for shapes that have none. -/
def shapeAt (shape : Shape) (look : LayerLook) (source : Unit → Except FunctionFailure (Option Sample)) (p : Point) : Except FunctionFailure
    (Option Sample) :=
  if !look.clip.has p then .ok none
  else match shape with
    | .fill rule path => if pathHas rule path p then source () else .ok none
    | .stroke pen matrix path => if (adjustedPen look pen matrix).strokes matrix path p then source () else .ok none
    | .stencil stencil matrix => match (Matrix.inverse? matrix).bind fun back => Image.sampleAt? stencil.samples (back.apply p) with
      | some (x, y) => if stencil.paints x y then source () else .ok none
      | none => .ok none
    | .image image matrix => match (Matrix.inverse? matrix).bind fun back => image.at? (back.apply p) with
      | some (color, part) =>
        -- 11.6.5.2, 0x13d5234f; table 144
        let (space, color) := match image.space, image.soft.bind (·.matte) with
          | .indexed base _ table, some matte => (base, withoutMatte base matte part (base.entryAt table ((color.headD 0).floor.toNat)))
          | space, some matte => (space, withoutMatte space matte part color)
          | space, none => (space, color)
        .ok (some (if look.alphaIsShape then { space, color, shape := part, alpha := part } else { space, color, alpha := part }))
      | none => .ok none
    | .shading shading matrix => match (Matrix.inverse? matrix).map (·.apply p) with
      | some q => (shading.colorAt? q).map (·.map fun color => { space := shading.space, color })
      | none => .ok none

mutual

/-- What a layer is in its group at a point (11.4), as an element with its colors in the space of that group (11.6.6, 0x7d2145b0; 11.7.2:
0x7ee8c83f, 0xc2c38a3e, 0x177e1c52, 0x74b8fecf; 11.3.4: 0x2209c695, 0x0015734e; 11.6.3, 0x490ea05d). -/
def element (target : Target) (mixing : Mixing) (p : Point) : (fuel : Nat) → Layer → Except FunctionFailure (Option Element)
  | 0, _ => .error .undefinedResult
  | fuel + 1, .object shape source look mask => do
    let some sample ← shapeAt shape look (fun _ => colorOf target mixing p fuel source) p | return none
    let inkContext : InkContext := { device := target.device, place := target.place, mixing, state := look.conversion }
    let (color, named) ← match sample.mixed with
      | true => pure (sample.color, none)
      | false => inkContext.colorOf sample.space sample.color
    let inputs ← inputs target mixing p fuel look mask
    if look.overprint && target.device.supportsOverprint then
      -- Table 146
      let inking : Inking := match named, sample.space, source with
        | some places, _, _ => .spots places
        | none, .cmyk, .color .. => .directCmyk
        | none, _, _ => .process
      let blending := overprinting mixing inking look.overprintMode
      if look.blend = .normal then return some (.object color sample.shape sample.alpha { inputs with blending })
      -- 11.7.4.3: 0x0268b678, 0xb0626436
      else return some (.group false false Except.ok Except.ok [.object color sample.shape sample.alpha { blending }] inputs)
    else return some (.object color sample.shape sample.alpha inputs)
  | fuel + 1, .group isIsolated isKnockout space layers look mask => do
    if !look.clip.has p then return none
    let own := mixing.below isIsolated space
    let elements ← elements target own p fuel layers
    let state := look.conversion
    -- Between two spaces that are the same nothing is done.
    let into := mixing.onProcess (target.device.convert state own.space mixing.space)
    let out := own.onProcess (target.device.convert state mixing.space own.space)
    let isOther := isIsolated && space.isSome
    return some (.group isIsolated isKnockout (if isOther then into else Except.ok) (if isOther then out else Except.ok) elements
      (← inputs target mixing p fuel look mask))

def elements (target : Target) (mixing : Mixing) (p : Point) : (fuel : Nat) → List Layer → Except FunctionFailure (List Element)
  | 0, _ => .error .undefinedResult
  | _ + 1, [] => .ok []
  | fuel + 1, layer :: rest => do
    let first ← element target mixing p fuel layer
    return first.toList ++ (← elements target mixing p fuel rest)

/-- The color that an object is painted with at a point: one for all points, or that of a pattern, which is a group by itself (11.6.7:
0x1eb010bf, 0x8aaa5608; 11.6.4.2, 0x5b879f91; 8.6.6.2, 0xe80c4cd1). -/
def colorOf (target : Target) (mixing : Mixing) (p : Point) : (fuel : Nat) → Source → Except FunctionFailure (Option Sample)
  | 0, _ => .error .undefinedResult
  | fuel + 1, source => match source with
    | .color space color => .ok (some { space, color })
    | .own => .ok none
    -- 11.6.7, 0x09918fa8
    | .shading shading matrix _ _ => match (Matrix.inverse? matrix).map (·.apply p) with
      | none => .ok none
      | some q => do
        let color ← shading.colorAt? q
        return (color <|> shading.background).map fun color => { space := shading.space, color }
    | .tiling cell matrix layers => match Matrix.inverse? matrix with
      | none => .ok none
      | some back => do
        let q := back.apply p
        -- The cells that can have the point: it is moved back by the place of each, and the cell at the origin is asked.
        let cells := Pattern.cellsIn cell ⟨q.x, q.y, q.x, q.y⟩
        let elements ← tiles target mixing matrix layers fuel (cells.map fun at' => matrix.apply ⟨q.x - at'.x, q.y - at'.y⟩)
        let result ← composite mixing.nothing 0 true false elements
        return if result.shape = 0 then none else some { space := mixing.space, color := result.color, mixed := true, shape := result.shape
                                                         alpha := result.alpha }

/-- The elements of the cells of a pattern, one after the other. -/
def tiles (target : Target) (mixing : Mixing) (matrix : Transform) (layers : List Layer) : (fuel : Nat) → List Point
    → Except FunctionFailure (List Element)
  | 0, _ => .error .undefinedResult
  | _ + 1, [] => .ok []
  | fuel + 1, p :: rest => do return (← elements target mixing p fuel layers) ++ (← tiles target mixing matrix layers fuel rest)

/-- What the state gives to the shape and the opacity of an object (11.6.4: 0xd8327077, 0x2f9b7720, 0xb18dc470; 11.6.2, 0x3bd53236), with
its blend mode for the colors of the group (11.7.4.2, 0x67d1d09d). -/
def inputs (target : Target) (mixing : Mixing) (p : Point) : (fuel : Nat) → LayerLook → Option Masking → Except FunctionFailure Inputs
  | 0, _, _ => .error .undefinedResult
  | fuel + 1, look, mask => do
    let value ← match mask with
      | some mask => maskAt target mixing p fuel mask
      | none => pure 1
    let blending := blendingWith mixing look.blend
    return if look.alphaIsShape then { maskShape := value, constantShape := look.alpha, blending }
      else { maskOpacity := value, constantOpacity := look.alpha, blending }

/-- The value of a soft mask at a point (11.6.5.1: 0x477e1cdf, 0x9dfa0d51, 0xf13bffb9; 11.5.2, 0x8ea7c312; 11.5.3, 0x694e4532; table 142,
0xe4008244). No ink of its own is in it (0x6fc7b6ea, 0xb6507ac7; 11.7.3, 0x9f824f9f). -/
def maskAt (target : Target) (mixing : Mixing) (p : Point) : (fuel : Nat) → Masking → Except FunctionFailure Rat
  | 0, _ => .error .undefinedResult
  | fuel + 1, .mk kind space isIsolated isKnockout layers transfer => do
    let own : Mixing := match space with
      | some space => { space := mixing.standsFor space, around := mixing.around }
      | none => { mixing with inks := [] }
    let elements ← elements target own p fuel layers
    let value ← maskValue kind (fun color => target.device.brightness own.space (color.take own.space.size)) isIsolated isKnockout elements
    match transfer with
    | some function => return ColorSpace.unit.clip (← function.single value)
    | none => return ColorSpace.unit.clip value

end

/-- The color of a page at a point, in the space of the device (11.4.7: 0xfb14e2bc, 0xfbf624a5, 0x94ecf99f, 0xc70f83f3; 11.6.6, 0xb4255f9b;
11.7.5.3, 0xd2c53ff9): its colors are mixed in the space that the page says, or in that of the device, and the result is put on the color of
the paper or the screen. The inks of the device stay beside it. -/
def pageAt (target : Target) (medium : List Rat) (isKnockout : Bool) (space : Option ColorSpace) (layers : List Layer) (fuel : Nat)
    (p : Point) : Except FunctionFailure (List Rat) := do
  let mixing : Mixing := { space := space.getD target.device.space, inks := target.device.inks }
  let elements ← elements target mixing p fuel layers
  let page ← composite mixing.nothing 0 true isKnockout elements
  let n := mixing.space.size
  let color := (← target.device.convert {} target.device.space mixing.space (page.color.take n)) ++ page.color.drop n
  return (medium.zip color).map fun (w, c) => (1 - page.alpha) * w + page.alpha * c

/-! ## Pixels (10.7) -/

/-- The middle of a pixel, which is the one place of it that an image is asked for (10.7.4: 0x08b679dc, 0x6222d586, 0x7c4d9379). -/
def middle (i j : Int) : Point := ⟨(i : Rat) + 1 / 2, (j : Rat) + 1 / 2⟩

/-- Places in a pixel, whose square has its lower and its left side and not the others (10.7.4): so many along both axes. -/
def placesIn (count : Nat) (i j : Int) : List Point :=
  (List.range count).flatMap fun (b : Nat) => (List.range count).map fun (a : Nat) =>
    ⟨i + (2 * a + 1 : Nat) / (2 * count : Nat), j + (2 * b + 1 : Nat) / (2 * count : Nat)⟩

/-- Whether a shape of the text's own scan conversion paints a pixel (10.7.4: 0x51e76892, 0xe0afaeb4, 0xba9f4942 in 10.7.1): one that it
touches at all, be it ever so little, while a clip does the same and both have to hold (0x673e287c). That is asked at `count` places along
both axes here, so a shape that lies between them is not seen. -/
def touches (count : Nat) (has : Point → Bool) (i j : Int) : Bool := (placesIn count i j).any has

end Render

end Pdf
