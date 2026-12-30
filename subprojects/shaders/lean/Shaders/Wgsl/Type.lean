import Shaders.Wgsl.Gen.Names

/-!
# Types of WGSL

The types of §6, as the rules of the text write them. In a rule a name can stand for a type, for a number or for an address space: `vecN<T>`.
The types of a module have none of these.
-/

namespace Shaders.Wgsl

/-- The scalar types (§6.2.2 to §6.2.4) and the abstract ones, which a module cannot write (§6.2.1). -/
inductive Scalar where
  | bool
  | abstractInt
  | abstractFloat
  | i32
  | u32
  | f32
  | f16
deriving DecidableEq, Repr, Inhabited

/-- Something, or in a rule a name that stands for it. -/
inductive Slot (α : Type) where
  | is (value : α)
  | param (name : String)
deriving DecidableEq, Repr

/-- The dimensions of a texture (§6.6). -/
inductive Dimension where
  | d1
  | d2
  | d3
  | cube
deriving DecidableEq, Repr

/-- The types of textures (§6.6). `arrayed` says whether a texture has several layers. -/
inductive Texture where
  /-- `texture_2d<f32>` (§6.6.2). -/
  | sampled (dimension : Dimension) (arrayed : Bool) (of : Slot Scalar)
  /-- `texture_multisampled_2d<f32>` (§6.6.3). -/
  | multisampled (of : Slot Scalar)
  /-- `texture_depth_multisampled_2d` (§6.6.3). -/
  | depthMultisampled
  /-- `texture_external` (§6.6.4). -/
  | external
  /-- `texture_storage_2d<rgba8unorm, write>` (§6.6.5). -/
  | storage (dimension : Dimension) (arrayed : Bool) (format : Slot TexelFormat) (access : Slot AccessMode)
  /-- `texture_depth_2d` (§6.6.6). -/
  | depth (dimension : Dimension) (arrayed : Bool)
deriving DecidableEq, Repr

/-- The functions whose results have types that a module cannot write: `__frexp_result_f32` (§17.5). -/
inductive Splitting where
  | frexp
  | modf
deriving DecidableEq, Repr

/-- The types that an enumerant can have (§6.4). -/
inductive Enumeration where
  | accessMode
  | addressSpace
  | texelFormat
deriving DecidableEq, Repr

/-- A type (§6). -/
inductive Ty where
  | scalar (is : Scalar)
  /-- `vec3<f32>` (§6.2.6). -/
  | vec (size : Slot Nat) (of : Slot Scalar)
  /-- `mat4x3<f32>`, with 4 columns and 3 rows (§6.2.7). -/
  | mat (columns rows : Slot Nat) (of : Slot Scalar)
  /-- `atomic<u32>` (§6.2.8). -/
  | atomic (of : Ty)
  /-- `array<f32, 4>`, or `array<f32>`, whose size a buffer decides (§6.2.9). -/
  | array (of : Ty) (count : Option (Slot Nat))
  /-- A structure of the module, by its name (§6.2.10). -/
  | struct (name : String)
  /-- `buffer<64>`, or `buffer` (§6.3). -/
  | buffer (bytes : Option (Slot Nat))
  /-- A reference to memory, which a module cannot write (§6.5.3). -/
  | ref (space : Slot AddressSpace) (store : Ty) (access : Slot AccessMode)
  /-- `ptr<function, f32, read_write>` (§6.5.3). -/
  | ptr (space : Slot AddressSpace) (store : Ty) (access : Slot AccessMode)
  /-- Some components of a vector in memory, which has `size` of them (§6.5.4). -/
  | swizzle (space : Slot AddressSpace) (of : Slot Scalar) (size kept : Slot Nat)
  | texture (is : Texture)
  | sampler
  | comparisonSampler
  /-- `__frexp_result_vec2_f32`. -/
  | parts (of : Splitting) (size : Option (Slot Nat)) (component : Scalar)
  /-- `__atomic_compare_exchange_result<T>` (§17.8.5). -/
  | exchanged (of : Ty)
  /-- The type of an expression that denotes a type (§6.1). -/
  | allTypes
  | enumeration (is : Enumeration)
  /-- In a rule, a name that stands for a type. -/
  | param (name : String)
deriving DecidableEq, Repr

end Shaders.Wgsl
