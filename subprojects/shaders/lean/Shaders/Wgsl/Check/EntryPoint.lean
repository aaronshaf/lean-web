import Shaders.Wgsl.Check.Access
import Shaders.Wgsl.Check.Rejection

/-!
# Entry points

What WGSL asks of the functions that a pipeline can begin with (§11.4, §13), and of all that they reach: which built-in values and locations their inputs and
outputs have, and which variables and functions can be used in which stage.
-/

namespace Shaders.Wgsl

/-! ## Inputs and outputs (§13.3.1) -/

/-- One input or output of an entry point. -/
structure Datum where
  name : String
  type : Ty
  io : IoAttributes
deriving Repr

/-- “Each parameter must either be a shader stage input, or it must be declared with a structure type where each structure member is a shader stage input.” -/
def dataOf (Γ : Types) (name : String) (type : Ty) (io : IoAttributes) : List Datum :=
  match type with
  | .struct s =>
    if io.builtin.isSome ∨ io.location.isSome then [{ name, type, io }]
    else ((Γ.structure? s).map fun s => s.members.map fun m => { name := m.name, type := m.type, io := m.io }).getD []
  | _ => [{ name, type, io }]

/-- Whether a built-in value is one of a stage in a direction, with this type (§13.3.1.1). -/
def isBuiltinValue (stage : Stage) (direction : Direction) (value : BuiltinValue) (type : Ty) : Bool :=
  Gen.builtinValues.any fun row => row.value = value && row.stage = stage && row.direction = direction &&
    match row.type, type with
    -- “N” of `clip_distances` is at most the number in the table.
    | (.array of (some (.param _)), some most), .array own (some (.is n)) => own = of ∧ n ≤ most
    | (t, _), own => t = own

/-- The scalars of a location. -/
private def isIntegerType : Ty → Bool
  | .scalar s | .vec _ (.is s) => s = .i32 ∨ s = .u32
  | _ => false

/-- What is wrong with the inputs or the outputs of an entry point. -/
def checkData (stage : Stage) (direction : Direction) (all : List Datum) : Option Rejection :=
  let first : Option Rejection := all.findSome? fun d =>
    match d.io.builtin, d.io.location with
    | some value, _ => if isBuiltinValue stage direction value d.type then none else some (.builtinValue value)
    | none, some _ =>
      -- “A compute shader must not have user-defined inputs or outputs.”
      if stage = .compute then some .locationInCompute
      -- “User-defined vertex outputs and fragment inputs of scalar or vector integer type must always be specified with interpolation type flat.”
      else if isIntegerType d.type ∧ (stage = .vertex ∧ direction = .output ∨ stage = .fragment ∧ direction = .input) ∧
        !(d.io.interpolation.any (·.1 = .flat)) then some .integerNotFlat
      else if d.io.blendSource.isSome ∧ !(stage = .fragment ∧ direction = .output) then some .blendSource
      else none
    | none, none => some (.notInInterface d.name)
  let values := all.filterMap (·.io.builtin)
  let locations := all.filterMap fun d => d.io.location.map (·, d.io.blendSource)
  first.or
    (((values.find? fun v => (values.filter (· = v)).length > 1).map .builtinTwice).or
      ((locations.find? fun l => (locations.filter (· = l)).length > 1).map fun l => .locationTwice l.1))

/-! ## What an entry point reaches (§13.2, §13.3) -/

/-- “The set of functions in a shader stage is the union of: The entry point function for the stage. The targets of function calls from within the body of a
function in the shader stage, whether or not that call is executed.” Functions come after those that they call. -/
def reach (functions : List Routine) (entry : String) : List Routine :=
  (functions.foldr (init := (([entry], []) : List String × List Routine)) fun f (names, found) =>
    if names.contains f.name then
      let calls := f.terms.filterMap fun
        | .call _ (.function name) _ _ => some name
        | _ => none
      (calls ++ names, f :: found)
    else (names, found)).2

/-- The variables at module scope that some functions mention: “A declaration D is statically accessed by a shader when: An identifier resolving to D appears in
the declaration of any of the functions in the shader stage.” -/
def staticVariables (p : Program) (functions : List Routine) : List GlobalVariable :=
  let names := (functions.flatMap Routine.terms).filterMap fun
    | .variable (.global name) _ => some name
    | _ => none
  p.variables.filter fun v => names.contains v.name

/-- The stages where a built-in function must not be used. §17.6, §17.7.8 to §17.7.10: “Must only be used in a fragment shader stage.” §17.8: “Atomic built-in
functions must not be used in a vertex shader stage.” §17.11: “All synchronization functions must only be used in the compute shader stage.” §17.12
and §17.13: “Must only be used in a fragment or compute shader stage.” -/
def isStageOf (name : String) (stage : Stage) : Bool :=
  let isDerivative : Bool := name.startsWith "dpd" ∨ name.startsWith "fwidth" ∨ name ∈ ["textureSample", "textureSampleBias", "textureSampleCompare"]
  if isDerivative then stage = .fragment
  else if name.startsWith "atomic" then stage ≠ .vertex
  else if name ∈ ["storageBarrier", "textureBarrier", "workgroupBarrier", "workgroupUniformLoad"] then stage = .compute
  else if name.startsWith "subgroup" ∨ name.startsWith "quad" then stage ≠ .vertex
  else true

/-- What is wrong with what an entry point uses. -/
def checkReach (p : Program) (stage : Stage) (functions : List Routine) : Option (Place × Rejection) :=
  let place := ((functions.getLast?).map (·.place)).getD 0
  let builtin := (functions.flatMap Routine.terms).findSome? fun
    | .call site (.builtin name _) _ _ => if isStageOf name stage then none else some (site.place, Rejection.builtinInStage name stage)
    | _ => none
  let discard := functions.findSome? fun f =>
    if stage ≠ .fragment ∧ (commandsOf f.body).any (fun | .discard => true | _ => false) then some (f.place, Rejection.discardInStage stage) else none
  let variables := staticVariables p functions
  let variable_ := variables.findSome? fun v =>
    let isStorageTexture := match v.store with
      | .texture (.storage _ _ _ (.is mode)) => mode ≠ .read
      | _ => false
    let isAllowed : Bool := match v.space with
      | .workgroup => stage = .compute
      | .storage => stage ≠ .vertex ∨ v.access = .read
      | .handle => stage ≠ .vertex ∨ !isStorageTexture
      | _ => true
    if isAllowed then none else some (place, Rejection.variableInStage v.name stage)
  let bindings := variables.filterMap (·.binding)
  let twice := (bindings.find? fun b => (bindings.filter (· = b)).length > 1).map fun b => (place, Rejection.bindingTwice b.1 b.2)
  let immediates := if (variables.filter (·.space = .immediate)).length > 1 then some (place, Rejection.twoImmediates) else none
  builtin.or (discard.or (variable_.or (twice.or immediates)))

/-- What is wrong with an entry point. -/
def checkEntryPoint (p : Program) (f : Routine) (stage : Stage) : Option (Place × Rejection) :=
  let Γ := p.types
  let inputs := f.parameters.flatMap fun x => dataOf Γ x.name x.type x.io
  let outputs := match f.returns with
    | some t => dataOf Γ f.name t f.returnIo
    | none => []
  let interface := (checkData stage .input inputs).or (checkData stage .output outputs)
  -- “A vertex shader must return the position built-in output value.”
  let position := if stage = .vertex ∧ !outputs.any (·.io.builtin = some .position) then some Rejection.positionMissing else none
  ((interface.or position).map (f.place, ·)).or (checkReach p stage (reach p.functions f.name))

end Shaders.Wgsl
