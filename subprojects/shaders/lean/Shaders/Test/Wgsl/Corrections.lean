import Shaders.Wgsl.Parse

/-!
# The corrections of WGSL's grammar

Each has a page in `docs/spec-issues/`, an entry in `DIFFERENCES.md`, and a test here that names it.
-/

namespace Shaders.Test.Wgsl.Corrections

open Shaders.Wgsl

/-- A fragment shader whose result has an attribute. -/
def shader (result : String) : String := s!"@fragment fn main() -> {result} f32 \{ return 1.0f; }"

/-- spec 067 FR17 (`wgsl-depth-mode`): a built-in value can have a depth mode, as the table of §13.3.1.1.2 writes it, and nothing more. -/
def built_in_values_have_depth_modes : Bool :=
  ["@builtin(frag_depth)", "@builtin(frag_depth,)", "@builtin(frag_depth, greater)", "@builtin(frag_depth, less,)"].all
    (fun result => (parse (shader result)).isOk) ∧
  ["@builtin()", "@builtin(frag_depth, greater, less)", "@builtin(frag_depth greater)", "@builtin(,greater)"].all
    fun result => !(parse (shader result)).isOk

#guard built_in_values_have_depth_modes

end Shaders.Test.Wgsl.Corrections
