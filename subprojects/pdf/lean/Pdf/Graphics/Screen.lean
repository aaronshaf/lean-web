import Pdf.Graphics.Device

/-!
# A screen (ISO 32000-2, 10.2 and 10.3)

What a device makes of the light of a color is its own (10.3.1, 0x635f12c2). This one is an sRGB screen. Its three lights and its white are
those of ITU-R BT.709 (1.3, 1.4), and its curve is that of sRGB as ITU-T T.800 has it (I.5.3.3). A color whose space has another white is
first seen under that of the screen, by the linear Bradford transformation of ICC.1:2022, annex E.3. What each browser's viewer does
instead is its profile's (spec 070 FR17).
-/

namespace Pdf

namespace Xyz

/-- The light of a white, by where it is on the plane of all colors, when it is as bright as light can be. -/
def ofWhite (x y : Rat) : Xyz := ⟨x / y, 1, (1 - x - y) / y⟩

def numbers (light : Xyz) : List Rat := [light.x, light.y, light.z]

end Xyz

/-- Three rows of three numbers. -/
structure Rows where
  first : Xyz
  second : Xyz
  third : Xyz
deriving Repr, DecidableEq, Inhabited

namespace Rows

def dot (a b : Xyz) : Rat := a.x * b.x + a.y * b.y + a.z * b.z

def apply (rows : Rows) (v : Xyz) : Xyz := ⟨dot rows.first v, dot rows.second v, dot rows.third v⟩

/-- The way back, for rows that have one: by the products of two of them each. -/
def inverse? (rows : Rows) : Option Rows :=
  let ⟨a, b, c⟩ := rows
  let cross (u v : Xyz) : Xyz := ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩
  let (p, q, r) := (cross b c, cross c a, cross a b)
  let volume := dot a p
  if volume = 0 then none
  else some
    ⟨⟨p.x / volume, q.x / volume, r.x / volume⟩, ⟨p.y / volume, q.y / volume, r.y / volume⟩, ⟨p.z / volume, q.z / volume, r.z / volume⟩⟩

/-- spec 070 FR13: the way back leads to where it began. -/
theorem inverse_leads_back {rows back : Rows} (h : rows.inverse? = some back) (v : Xyz) : back.apply (rows.apply v) = v := by
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, ⟨g, h', i⟩⟩ := rows
  obtain ⟨x, y, z⟩ := v
  simp only [inverse?] at h
  split at h
  · simp at h
  · next isThere =>
    simp only [Option.some.injEq] at h
    subst h
    simp only [dot] at isThere
    simp only [apply, dot, Xyz.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind

end Rows

namespace Screen

/-- The white of the screen (BT.709, 1.4). -/
def white : Xyz := .ofWhite (3127 / 10000) (3290 / 10000)

/-- The space whose light is what the screen gives for red, green and blue without its curve: `ColorSpace.ofChromaticities` has the light
of each of the three for where they are (BT.709, 1.3). -/
def lights : Xyz × Xyz × Xyz :=
  (ColorSpace.ofChromaticities (64 / 100, 33 / 100) (30 / 100, 60 / 100) (15 / 100, 6 / 100) (3127 / 10000, 3290 / 10000)).2

/-- From three columns to three rows. -/
def rowsOf (columns : Xyz × Xyz × Xyz) : Rows :=
  let (a, b, c) := columns
  ⟨⟨a.x, b.x, c.x⟩, ⟨a.y, b.y, c.y⟩, ⟨a.z, b.z, c.z⟩⟩

/-- From light to how much of each of the three the screen has to give. -/
def fromLight : Rows := (rowsOf lights).inverse?.get (by decide +kernel)

/-- The cones of an eye (ICC.1:2022, E.3, equation E.1). -/
def cones : Rows :=
  ⟨⟨8951 / 10000, 2664 / 10000, -1614 / 10000⟩, ⟨-7502 / 10000, 17135 / 10000, 367 / 10000⟩, ⟨389 / 10000, -685 / 10000, 10296 / 10000⟩⟩

/-- A light under another white, that looks as it did under its own (equations E.2 to E.4). -/
def adapted (own other light : Xyz) : Xyz :=
  if own = other then light
  else
    let (a, b, c) := (cones.apply own, cones.apply other, cones.apply light)
    let part (own other x : Rat) : Rat := if own = 0 then x else x * other / own
    (cones.inverse?.get (by decide +kernel)).apply ⟨part a.x b.x c.x, part a.y b.y c.y, part a.z b.z c.z⟩

/-- The value of a component for how much light it has to give: the way back from I-2 and I-3 of T.800 (I.5.3.3), which leads from the
value to the light. -/
def curve (light : Rat) : Except FunctionFailure Rat :=
  let light := max 0 (min 1 light)
  -- The straight part ends where the value is 0.04045.
  if light ≤ 4045 / 100000 / (1292 / 100) then .ok (light * (1292 / 100))
  else (Function.power light (10 / 24)).map fun root => 1055 / 1000 * root - 55 / 1000

/-- Red, green and blue of the screen for a light under a white. As they are, whatever the white, for the intent that wants the light
itself (8.6.5.8, table 69). -/
def rgbOf (own : Xyz) (intent : Intent) (light : Xyz) : Except FunctionFailure (Rat × Rat × Rat) := do
  let part := fromLight.apply (if intent = .absolute then light else adapted own white light)
  return (← curve part.x, ← curve part.y, ← curve part.z)

/-- The numbers of a space for a light: those of a space of the device from red, green and blue by the formulas of 10.4.2, and those of a
space of CIE in which colors are mixed by the way back through its own functions (8.6.5.2, 8.6.5.3), if there is one. A profile that nobody
here understands is as good as the space that stands for it. -/
def numbersOf (own : Xyz) (intent : Intent) (light : Xyz) : (target : ColorSpace) → Except FunctionFailure (List Rat)
  | .calGray white _ gamma => do return [← back gamma (adapted own white light).y]
  | .calRgb white _ (g₁, g₂, g₃) columns => do
    let some rows := (rowsOf columns).inverse? | throw .undefinedResult
    let part := rows.apply (adapted own white light)
    return [← back g₁ part.x, ← back g₂ part.y, ← back g₃ part.z]
  | .icc _ alternate _ => numbersOf own intent light alternate
  | .gray => do let (r, g, b) ← rgbOf own intent light; return [grayOfRgb r g b]
  | .cmyk => do let (r, g, b) ← rgbOf own intent light; cmykOfRgb .ok .ok r g b
  | _ => do let (r, g, b) ← rgbOf own intent light; return [r, g, b]
where
  back (gamma x : Rat) : Except FunctionFailure Rat := (Function.power (max 0 x) (1 / gamma)).map ColorSpace.unit.clip

/-- The same with what the state says of black. Where that is to be moved to the black of the screen, another standard says how (8.6.5.9,
0x985c5ca6), which is not here; where it is left to whoever shows the page (0x0baee015), nothing is moved. -/
def ofLight (target : ColorSpace) (own _black : Xyz) (intent : Intent) (blackPoint : Option Bool) (light : Xyz)
    : Except FunctionFailure (List Rat) :=
  if blackPoint = some true then .error (.wrong (.unsupported "to move the black of a color to that of the screen (8.6.5.9, by ISO 18619)"))
  else numbersOf own intent light target

/-- The screen as a device. No profile is understood here yet (spec 065 FR14), so the space that stands for one counts (table 65,
0x0c467dea). -/
def device : Device := { space := .rgb, ofLight, ofProfile? := fun _ _ _ => none }

/-- spec 070 FR13: the three lights of the screen are its white together, whatever a color was seen under white stays white, and black
black. A page that wants its black moved is told that nobody does that here. -/
def whites_stay_white : Bool :=
  let d50 : Xyz := .ofWhite (3457 / 10000) (3585 / 10000)
  let (a, b, c) := lights
  let rgb (own : Xyz) (intent : Intent) (light : Xyz) := (rgbOf own intent light).toOption
  (⟨a.x + b.x + c.x, a.y + b.y + c.y, a.z + b.z + c.z⟩ : Xyz) == white
    && rgb white .relative white == some (1, 1, 1) && rgb d50 .relative d50 == some (1, 1, 1)
    && rgb d50 .relative ⟨0, 0, 0⟩ == some (0, 0, 0) && (rgb d50 .absolute d50).any (· != (1, 1, 1))
    && (ofLight .rgb d50 ⟨0, 0, 0⟩ .relative (some false) d50).toOption == some [1, 1, 1]
    && ofLight .rgb d50 ⟨0, 0, 0⟩ .relative (some true) d50 matches .error (.wrong (.unsupported _))

#guard whites_stay_white

end Screen

end Pdf
