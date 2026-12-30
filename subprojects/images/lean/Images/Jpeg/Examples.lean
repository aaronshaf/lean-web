import Images.Jpeg.Files

/-!
# The examples of T.81 and T.871, as theorems

What a definition gives for the numbers that the texts work out themselves.
-/

namespace Images.Jpeg

open Images.Gen.Jpeg

/-- The first example of T.81's §A.1.1: 512 by 512 samples with the factors 4 by 1, 2 by 2 and 1 by 1. -/
theorem sizes_are_those_of_the_example :
    let frame : Array FrameComponent := #[⟨0, 4, 1, 0⟩, ⟨1, 2, 2, 0⟩, ⟨2, 1, 1, 0⟩]
    (mostH frame, mostV frame) = (4, 2) ∧ frame.toList.map (fun c => (columns frame 512 c, lines frame 512 c)) = [(512, 256), (256, 512), (128, 256)] := by decide

/-- Figure A.3: four components with the factors 2 by 2, 2 by 1, 1 by 2 and 1 by 1, whose groups stand in rows of three. Each unit has its row and its column there. -/
theorem units_are_in_the_order_of_figure_A_3 :
    let order : Order := { factors := #[(2, 2), (2, 1), (1, 2), (1, 1)], across := 3, down := 2 }
    let group (n : Nat) := (List.range order.size).map fun k => let u := order.unit n k; (u.component + 1, u.y * 10 + u.x)
    group 0 = [(1, 0), (1, 1), (1, 10), (1, 11), (2, 0), (2, 1), (3, 0), (3, 10), (4, 0)] ∧
      group 1 = [(1, 2), (1, 3), (1, 12), (1, 13), (2, 2), (2, 3), (3, 1), (3, 11), (4, 1)] ∧
      group 2 = [(1, 4), (1, 5), (1, 14), (1, 15), (2, 4), (2, 5), (3, 2), (3, 12), (4, 2)] ∧
      group 3 = [(1, 20), (1, 21), (1, 30), (1, 31), (2, 10), (2, 11), (3, 20), (3, 30), (4, 10)] := by decide

/-- §K.10: samples from 131 to 123 around the level shift, halved by the quotient and by the shift. -/
theorem shifts_and_quotients_are_those_of_the_example :
    ([131, 130, 129, 128, 127, 126, 125, 124, 123] : List Int).map (fun sample => let v := shiftDown 8 sample; (v, divided 1 v, shifted 1 v)) =
      [(3, 1, 1), (2, 1, 1), (1, 0, 0), (0, 0, 0), (-1, 0, -1), (-2, -1, -1), (-3, -1, -2), (-4, -2, -2), (-5, -2, -3)] := by decide

/-- T.871's figure 1: components of 256 by 288, 128 by 144 and 64 by 96 samples, with the place of the first sample of each. -/
theorem offsets_are_those_of_the_example :
    ([(256, 288), (128, 144), (64, 96)] : List (Nat × Nat)).map (fun (samples, lines) => (Files.offset 256 samples, Files.offset 288 lines)) =
      [(0, 0), (1 / 2, 1 / 2), (3 / 2, 1)] := by decide +kernel

end Images.Jpeg
