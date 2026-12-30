import Images.Gen.Jpeg.Coding
import Images.Gen.Jpeg.Contexts
import Images.Jpeg.Machine

/-!
# Which statistics a decision has (T.81, tables F.4, F.5, G.2 and H.3)

The arithmetic coder learns for each kind of decision how likely it is. `Images.Gen.Jpeg.Contexts` has the tables that say which place belongs to which decision,
and here are the functions that they name.
-/

namespace Images.Jpeg

open Images.Gen.Jpeg

/-- In which class a difference is: 0, small and positive, small and negative, large and positive, large and negative. What is not above the lower bound is like 0, which
is excluded, and what is not above the upper one is small, which is included (§F.1.4.4.1.2). -/
def Conditions.classOf (c : Conditions) (difference : Int) : Nat :=
  if difference.natAbs ≤ (if c.L = 0 then 0 else 2 ^ (c.L - 1)) then 0
  else if difference.natAbs ≤ 2 ^ c.U then if 0 < difference then 1 else 2
  else if 0 < difference then 3 else 4

/-- The first context of a DC difference, by the one before it in the same component: each class has four (§F.1.4.4.1.3). -/
def DC_Context (c : Conditions) (Da : Int) : Int := 4 * c.classOf Da

/-- Coefficients up to Kx have other statistics for their size than those behind it (§F.1.4.4.2). -/
def AC_Context (Kx : Nat) (K : Int) : Int := if K ≤ Kx then 189 else 217

/-- The first context of a difference of the lossless process, by those to the left and above, from figure H.2 (§H.1.2.3.1 and §H.1.2.3.2). -/
def L_Context (c : Conditions) (Da Db : Int) : Int := ((losslessConditioning[c.classOf Da]!)[c.classOf Db]! : Nat)

/-- The contexts for the size of such a difference: others where the one above is large (§H.1.2.3.2). -/
def X1_Context (c : Conditions) (Db : Int) : Int := if c.classOf Db ≤ 2 then 100 else 129

/-- The contexts of a DC difference, behind this one of the same component. -/
def dcModel (c : Conditions) (Da : Int) : Model := fun _ => dcContexts Da (DC_Context c)

/-- The contexts of the AC coefficients. There is none behind the last one of the band. -/
def acModel (Kx : Nat) : Model := fun r c => if r.K ≤ r.Se then acContexts r.K (AC_Context Kx) c else some (-1)

/-- The contexts of the AC coefficients in a scan that adds a bit to them. -/
def refinedModel : Model := fun r c => if r.K ≤ r.Se then refinedContexts r.K c else some (-1)

/-- The contexts of a difference of the lossless process, by the differences to the left and above. -/
def losslessModel (c : Conditions) (Da Db : Int) : Model := fun _ => losslessContexts Da Db (L_Context c) (X1_Context c)

/-- How many places a table for DC differences has (§F.1.4.4.1.3), one for AC coefficients (§F.1.4.4.2), one for a scan that adds a bit (§G.1.3.3.1), and one for the
lossless process (§H.1.2.3.2). -/
def dcPlaces : Nat := 49
def acPlaces : Nat := 245
def refinedPlaces : Nat := 189
def losslessPlaces : Nat := 158

/-- A good value for Kx where only some of the coefficients are coded in a scan (§G.1.3.2). -/
def goodKx (Kmin Se : Int) : Int := Kmin + SRL (8 + Se - Kmin) 4

end Images.Jpeg
