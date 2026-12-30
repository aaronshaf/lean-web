import Shaders.Render.Merge

/-!
# Drawing

`render`, “the main rendering algorithm” of WebGPU §23.2: a draw call with the state that it is issued in, from the vertices to the attachments. A compute shader is run by `Shaders.Wgsl.dispatch` (§23.1).
-/

namespace Shaders.Render

open Raster.Real Shaders.Wgsl

/-! ## What is bound -/

/-- What a shader finds at a group and a binding (§8.2): a part of a buffer, a texture or a sampler. -/
inductive Resource where
  | buffer (is : Buffer)
  | handle (is : Handle)
deriving Repr, Inhabited

/-- Resources “under group index and binding GPUBindGroupLayoutEntry.binding”. -/
abbrev Bindings := List ((Nat × Nat) × Resource)

/-- The resources of a stage by the names of its variables: those that are bound, and the immediate data. -/
def resourcesOf (stage : ShaderStage) (all : Bindings) (immediates : Buffer) : List (String × Buffer) × List (String × Handle) :=
  let named := stage.variables.filterMap fun v =>
    if v.space = .immediate then some (v.name, Resource.buffer immediates) else (v.binding.bind (all.lookup ·)).map (v.name, ·)
  (named.filterMap fun | (n, .buffer b) => some (n, b) | _ => none, named.filterMap fun | (n, .handle h) => some (n, h) | _ => none)

/-- The bindings after a run of a stage. -/
def Bindings.after (all : Bindings) (stage : ShaderStage) (o : Outcome) : Bindings := all.map fun (place, r) =>
  match stage.variables.find? (·.binding = some place), r with
  | some v, .buffer b => (place, .buffer ((o.buffers.lookup v.name).getD b))
  | some v, .handle (.texture t) => (place, .handle (.texture ((o.textures.lookup v.name).getD t)))
  | _, r => (place, r)

/-! ## The pipeline and the state -/

/-- `GPUCullMode`: “Front-facing polygons are discarded.” “Back-facing polygons are discarded.” -/
inductive Cull where
  | none
  | front
  | back
deriving DecidableEq, Repr, Inhabited

/-- `GPURenderPipeline` (§10.3), for what is computed with it: WGSL §13.1, “A draw command uses a GPURenderPipeline to run a multi-stage process with two programmable stages among other fixed-function stages”. -/
structure RenderPipeline where
  /-- “A vertex shader stage maps input attributes for a single vertex into output attributes for the vertex.” (WGSL §13.1) -/
  vertex : ShaderStage
  /-- “A fragment shader stage processes each fragment, possibly producing a fragment output.” (WGSL §13.1) Without one “fragment.colors is empty”: “In no-color-output mode, pipeline does not produce any color attachment outputs.” (§23.2.8) -/
  fragment : Option ShaderStage := .none
  topology : Topology := .triangleList
  stripIndexFormat : Option IndexFormat := .none
  /-- `frontFace` is "ccw": “Polygons with vertices whose framebuffer coordinates are given in counter-clockwise order are considered front-facing.” Without it they are so “in clockwise order”. -/
  isCounterClockwise : Bool := true
  cull : Cull := .none
  /-- “If true, indicates that depth clipping is disabled.” -/
  unclippedDepth : Bool := false
  /-- “count: Number of samples per pixel.” -/
  samples : Nat := 1
  sampleMask : Nat := 0xFFFFFFFF
  alphaToCoverage : Bool := false
  targets : List (Option ColorTarget) := []
  depthStencil : Option DepthStencilState := .none

/-- `RenderState` (§17.2): what is set in a pass when a draw is issued. -/
structure RenderState where
  viewport : Viewport
  /-- `[[scissorRect]]`: the first pixel, and the one behind the last. -/
  scissor : (Int × Int) × (Int × Int)
  blendConstant : List Dyadic := [0, 0, 0, 0]
  stencilReference : Nat := 0
  indexBuffer : Option IndexBuffer := .none
  vertexBuffers : List VertexBuffer := []
  bindings : Bindings := []
  immediates : Buffer := #[]

/-- What a draw leaves. -/
structure RenderOutcome where
  attachments : Attachments
  bindings : Bindings
  /-- WGSL §2.2: if there is one, “the program may not behave as described in the rest of this specification.” -/
  errors : List DynamicError := []
  /-- Whether another way was allowed that is not between the bounds. -/
  isUnsure : Bool := false
  /-- The same for what shaders write to the bindings. -/
  hasUnsureWrites : Bool := false
  stopped : Option String := .none
deriving Repr, Inhabited

/-! ## A draw -/

/-- The numbers of a list, each once. -/
private def distinct (all : List Nat) : List Nat :=
  (all.foldl (init := ((#[], {}) : Array Nat × Std.HashSet Nat)) fun (out, seen) n => if seen.contains n then (out, seen) else (out.push n, seen.insert n)).1.toList

/-- Whether a stage can write to what others see. -/
def writesOutside (stage : ShaderStage) : Bool := stage.variables.any fun v => match v.store with
  | .texture (.storage _ _ _ (.is mode)) => mode ≠ .read
  | _ => v.space = .storage ∧ v.access ≠ .read

/-- The primitives of a draw for the vertices that the shader has made, with whether something about them is not known. WGSL §13.1: “Fixed-function stages map vertices into graphic primitives (such as triangles) which are then rasterized to
produce rasterization fragments.” -/
def primitivesOf (p : RenderPipeline) (vp : Viewport) (l : Latitude) (lists : List (List Nat)) (instances : List Nat) (vertexOf : Nat × Nat → Option Vertex) : List Primitive × Bool :=
  let all := instances.flatMap fun i => (lists.flatMap fun vl => assemble p.topology vl).zipIdx.map fun (vertices, n) => (vertices.filterMap fun v => vertexOf (i, v), n)
  all.foldr (init := ([], false)) fun (vertices, index) (rest, isUnsure) => match vertices.mapM Vertex.corner? with
    | none => (rest, true)
    | some corners =>
      -- A vertex that may lie in the plane of the eye, or behind it, is not known well enough.
      let isUnsure := isUnsure || corners.any fun c => c.w.range.has 0 && !c.w.range.isPoint
      match shapeOf corners vp l p.unclippedDepth with
      | none => (rest, isUnsure)
      | some shape =>
        let isFront : Decision := if !shape.isPolygon ∨ p.isCounterClockwise then shape.isFront else { shape.isFront with holds := !shape.isFront.holds }
        let isCulled := shape.isPolygon && match p.cull with | .none => false | .front => isFront.holds | .back => !isFront.holds
        let isUnsure := isUnsure || (shape.isPolygon && p.cull ≠ .none && !isFront.isSure)
        (if isCulled then rest else { shape, vertices, index, isFront } :: rest, isUnsure)

/-- `render`: “Resolve indices.” “Process vertices.” “Assemble primitives.” “Clip primitives.” “Rasterize.” “Process fragments.” “Write pixels.” Of a vertex that comes several times the shader runs once here: “The target platform caches the results
of vertex shader invocations. There is no guarantee that any vertexIndex that repeats more than once will result in multiple invocations.” (§23.2.2) -/
def draw (p : RenderPipeline) (s : RenderState) (call : DrawCall) (attachments : Attachments) (l : Latitude := {}) (choices : Choices := {}) : RenderOutcome :=
  let lists := resolveIndices call s.indexBuffer (if p.topology.isStrip then p.stripIndexFormat else none)
  let indices := distinct lists.flatten
  let instances := (List.range call.instanceCount).map (call.firstInstance + ·)
  let types := (locatedOf p.vertex.types p.vertex.entry .input).map fun (n, d) => (n, d.type)
  let places := instances.flatMap fun i => indices.map (i, ·)
  let inputs := places.map fun (i, v) => vertexInput s.vertexBuffers types v i
  -- “Optionally (implementation-defined), empty vertexIndexList and return, cancelling the draw call.”
  let isOutside := inputs.any (·.2)
  let (buffers, handles) := resourcesOf p.vertex s.bindings s.immediates
  let first := invoke p.vertex (inputs.map (·.1)) buffers choices handles
  let bindings := s.bindings.after p.vertex first
  let vertices : Std.HashMap (Nat × Nat) Vertex := .ofList ((places.zip first.results).filterMap fun (place, v) => v.map fun v => (place, vertexOf p.vertex v))
  let hasNoPosition := vertices.any fun _ v => match v.position with | [_, _, _, .float (.finite w) _ _] => w = 0 | _ => false
  let (primitives, isUnknown) := primitivesOf p s.viewport l lists instances (vertices[·]?)
  let primitives := primitives.toArray
  let start : RenderOutcome := {
    attachments, bindings
    errors := first.errors ++ if hasNoPosition then [.noPosition] else []
    isUnsure := first.isUnsure || isOutside || isUnknown
    hasUnsureWrites := isOutside && writesOutside p.vertex
    stopped := first.stopped }
  if start.stopped.isSome then start
  else
    let state : MergeState := {
      targets := p.targets, depthStencil := p.depthStencil, sampleMask := p.sampleMask, alphaToCoverage := p.alphaToCoverage
      blendConstant := s.blendConstant, stencilReference := s.stencilReference, viewport := s.viewport, latitude := l }
    let pixels := primitives.toList.zipIdx.map fun (one, i) => (i, one, rasterize one.shape p.samples s.scissor.1 s.scissor.2)
    match p.fragment with
    | none =>
      let fragments := pixels.flatMap fun (i, _, all) => all.map fun c => ({ primitive := i, pixel := c.pixel, samples := c.samples } : Fragment)
      { start with attachments := fragments.foldl (fun all f => merge state primitives f all) attachments }
    | some stage =>
      -- WGSL §13.1: “Typically, one fragment shader invocation is created for each rasterization fragment. More than one fragment invocation may be created if the rasterization fragment covers multiple samples.”
      let places := pixels.flatMap fun (i, one, all) => quadsOf i one.shape p.samples (isPerSample stage) all
      -- “If the rasterization fragment is near the boundary of the primitive, then additional helper invocations may also be created.”
      let inputs := places.map fun place => match primitives[place.primitive]? with
        | some one => fragmentInput stage one s.viewport place.covered place.sample (!place.isCovered.isPossible)
        | none => {}
      let (buffers, handles) := resourcesOf stage bindings s.immediates
      let second := invoke stage inputs buffers choices handles
      let fragments := (places.zip (second.results.zip second.helpers)).filterMap fun (place, result, isHelper) => if isHelper then none else some (fragmentOf stage place result)
      { attachments := fragments.foldl (fun all f => merge state primitives f all) attachments
        bindings := bindings.after stage second
        errors := start.errors ++ second.errors.filter (!start.errors.contains ·)
        isUnsure := start.isUnsure || second.isUnsure
        hasUnsureWrites := start.hasUnsureWrites || (writesOutside stage && places.any fun place => !place.isCovered.isSure)
        stopped := second.stopped }

/-- What is known of an attachment after a draw, against the texels that something else has there. -/
def RenderOutcome.check (o : RenderOutcome) (a : Attachment) (output : Array Nat) : Verdict :=
  if !o.errors.isEmpty ∨ o.isUnsure ∨ o.stopped.isSome then .consistentWithBounds else a.image.compare a.level output

end Shaders.Render
