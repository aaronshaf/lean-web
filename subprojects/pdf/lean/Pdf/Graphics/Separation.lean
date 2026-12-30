import Pdf.Graphics.Render

/-!
# Separations, and what they look like together (ISO 32000-2, 10.8.3)

A press prints each ink with a plate of its own (10.8.2). Whoever has none can still show what would come out (0xde903948): the page is
painted for a device with these inks, each ink is turned into the light that it leaves on white, and the inks lie over each other, so that
their lights multiply.
-/

namespace Pdf

/-- An ink of a press that is only imagined: its name, and the light that is left of white where so much of it is. -/
structure Plate where
  name : String
  light : Rat → Except FunctionFailure Xyz

namespace Plate

/-- The light of white, as it is for the plates (b). -/
def multiplied (white : Xyz) (lights : List Xyz) : Xyz :=
  lights.foldl (init := white) fun all light => ⟨all.x * light.x / white.x, all.y * light.y / white.y, all.z * light.z / white.z⟩

/-- The plate of an ink with a space of its own (0xde3a29a6): what the document says of it, which is a color of the other space of a
`Separation`, seen with the profile of the output or by the numbers of its table. `lightOf` leads from there to light. -/
def ofSpace (name : String) (space : ColorSpace) (lightOf : ColorSpace → List Rat → Xyz) : Plate :=
  { name, light := fun tint => (space.resolved [tint]).map fun (space, color) => lightOf space color }

/-- The page as it would be printed: the amounts of all inks at a point, in the order of the plates, as one light. -/
def together (white : Xyz) (plates : List Plate) (amounts : List Rat) : Except FunctionFailure Xyz := do
  return multiplied white (← (plates.zip amounts).mapM fun (plate, amount) => plate.light amount)

/-- spec 070 FR13: without any ink the paper stays white. -/
theorem nothing_is_white (white : Xyz) (plates : List Plate) (h : ∀ plate ∈ plates, plate.light 0 = .ok white) (x : white.x ≠ 0)
    (y : white.y ≠ 0) (z : white.z ≠ 0) :
    together white plates (plates.map fun _ => 0) = .ok white := by
  have lights : ((plates.zip (plates.map fun _ => (0 : Rat))).mapM fun (plate, amount) => plate.light amount)
      = Except.ok (plates.map fun _ => white) := by
    induction plates with
    | nil => rfl
    | cons plate rest ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, h plate List.mem_cons_self,
        ih fun own hp => h own (List.mem_cons_of_mem _ hp)]
      rfl
  have same : multiplied white (plates.map fun _ => white) = white := by
    clear h lights
    induction plates with
    | nil => rfl
    | cons plate rest ih =>
      simp only [multiplied, List.map_cons, List.foldl_cons, Rat.mul_div_cancel x, Rat.mul_div_cancel y, Rat.mul_div_cancel z]
      exact ih
  unfold together
  rw [lights]
  exact congrArg Except.ok same

/-- What a device shows of the plates at a point (d). -/
def shown (device : Device) (white : Xyz) (plates : List Plate) (amounts : List Rat) : Except FunctionFailure (List Rat) := do
  return device.ofLight device.space white ⟨0, 0, 0⟩ .relative none (← together white plates amounts)

/-- The device that is imagined (a): the four inks of a press and those with names, whose separations a page is painted into. -/
def press (screen : Device) (inks : List String) : Device := { screen with space := .cmyk, supportsOverprint := true, inks }

end Plate

end Pdf
