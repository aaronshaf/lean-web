import Shaders.Wgsl.Rule

/-!
# What the names of a rule stand for

A rule of WGSL is parameterized (§6.1): “We can make a fully elaborated type rule from a parameterized one by substituting a type for each of its
type parameters, using the same type for all occurrences of a given parameter in the rule. An assignment of types to a rule’s type parameters
is called a substitution.” Its names can stand for numbers, address spaces and more as well. Here a type of a rule is compared with one of a
module, which says what the names stand for, and is made one by putting that in their place.
-/

namespace Shaders.Wgsl

/-- What a name of a rule stands for. -/
inductive Bound where
  | type (is : Ty)
  /-- A number of components, elements or bytes. One that is only known when the pipeline is created is `.param`, with a text that says which
  expression it is. -/
  | count (is : Slot Nat)
  | space (is : AddressSpace)
  | access (is : AccessMode)
  | format (is : TexelFormat)
  | letter (is : Char)
  /-- The name of a member, or a swizzle name. -/
  | name (is : String)
  | indices (are : List Nat)
deriving DecidableEq, Repr

/-- What the names of a rule stand for. -/
abbrev Substitution := List (String × Bound)

namespace Substitution

/-- Let a name stand for something, if it does not stand for something else. -/
def bind (σ : Substitution) (name : String) (b : Bound) : Option Substitution :=
  match σ.lookup name with
  | none => some ((name, b) :: σ)
  | some other => if b = other then some σ else none

def type? (σ : Substitution) (name : String) : Option Ty := match σ.lookup name with
  | some (.type t) => some t
  | _ => none

def count? (σ : Substitution) : Slot Nat → Option (Slot Nat)
  | .is n => some (.is n)
  | .param name => match σ.lookup name with
    | some (.count n) => some n
    | _ => none

def scalar? (σ : Substitution) : Slot Scalar → Option (Slot Scalar)
  | .is s => some (.is s)
  | .param name => match σ.lookup name with
    | some (.type (.scalar s)) => some (.is s)
    | _ => none

def space? (σ : Substitution) : Slot AddressSpace → Option (Slot AddressSpace)
  | .is s => some (.is s)
  | .param name => match σ.lookup name with
    | some (.space s) => some (.is s)
    | _ => none

def access? (σ : Substitution) : Slot AccessMode → Option (Slot AccessMode)
  | .is a => some (.is a)
  | .param name => match σ.lookup name with
    | some (.access a) => some (.is a)
    | _ => none

def format? (σ : Substitution) : Slot TexelFormat → Option (Slot TexelFormat)
  | .is f => some (.is f)
  | .param name => match σ.lookup name with
    | some (.format f) => some (.is f)
    | _ => none

def texture? (σ : Substitution) : Texture → Option Texture
  | .sampled d arrayed of => (σ.scalar? of).map (.sampled d arrayed ·)
  | .multisampled of => (σ.scalar? of).map .multisampled
  | .storage d arrayed format access => do return .storage d arrayed (← σ.format? format) (← σ.access? access)
  | other => some other

/-- A type of a rule with what its names stand for. There is none while one of them stands for nothing. -/
def apply (σ : Substitution) : Ty → Option Ty
  | .param name => σ.type? name
  | .vec size of => do return .vec (← σ.count? size) (← σ.scalar? of)
  | .mat columns rows of => do return .mat (← σ.count? columns) (← σ.count? rows) (← σ.scalar? of)
  | .atomic of => (σ.apply of).map .atomic
  | .array of none => (σ.apply of).map (.array · none)
  | .array of (some count) => do return .array (← σ.apply of) (some (← σ.count? count))
  | .buffer (some bytes) => (σ.count? bytes).map (.buffer <| some ·)
  | .ref space store access => do return .ref (← σ.space? space) (← σ.apply store) (← σ.access? access)
  | .ptr space store access => do return .ptr (← σ.space? space) (← σ.apply store) (← σ.access? access)
  | .swizzle space of size kept => do
    return .swizzle (← σ.space? space) (← σ.scalar? of) (← σ.count? size) (← σ.count? kept)
  | .texture is => (σ.texture? is).map .texture
  | .parts of (some size) component => (σ.count? size).map fun n => .parts of (some n) component
  | .exchanged of => (σ.apply of).map .exchanged
  | other => some other

/-- Compare a number of a rule with one of a module. -/
def matchCount (σ : Substitution) : Slot Nat → Slot Nat → Option Substitution
  | .param name, n => σ.bind name (.count n)
  | .is m, n => if n = .is m then some σ else none

def matchScalar (σ : Substitution) : Slot Scalar → Slot Scalar → Option Substitution
  | .param name, .is s => σ.bind name (.type (.scalar s))
  | .is s, .is t => if s = t then some σ else none
  | _, _ => none

def matchSpace (σ : Substitution) : Slot AddressSpace → Slot AddressSpace → Option Substitution
  | .param name, .is s => σ.bind name (.space s)
  | .is s, .is t => if s = t then some σ else none
  | _, _ => none

def matchAccess (σ : Substitution) : Slot AccessMode → Slot AccessMode → Option Substitution
  | .param name, .is s => σ.bind name (.access s)
  | .is s, .is t => if s = t then some σ else none
  | _, _ => none

def matchFormat (σ : Substitution) : Slot TexelFormat → Slot TexelFormat → Option Substitution
  | .param name, .is s => σ.bind name (.format s)
  | .is s, .is t => if s = t then some σ else none
  | _, _ => none

def matchTexture (σ : Substitution) : Texture → Texture → Option Substitution
  | .sampled d a of, .sampled d' a' of' => if d = d' ∧ a = a' then σ.matchScalar of of' else none
  | .multisampled of, .multisampled of' => σ.matchScalar of of'
  | .storage d a format access, .storage d' a' format' access' =>
    if d = d' ∧ a = a' then (σ.matchFormat format format').bind (·.matchAccess access access') else none
  | .depthMultisampled, .depthMultisampled | .external, .external => some σ
  | .depth d a, .depth d' a' => if d = d' ∧ a = a' then some σ else none
  | _, _ => none

/-- Compare a type of a rule with one of a module: what the names stand for when the two are the same. -/
def matchType (σ : Substitution) : (rule own : Ty) → Option Substitution
  | .param name, own => σ.bind name (.type own)
  | .scalar s, .scalar t => if s = t then some σ else none
  | .vec n s, .vec m t => (σ.matchCount n m).bind (·.matchScalar s t)
  | .mat c r s, .mat c' r' t => (σ.matchCount c c').bind fun σ => (σ.matchCount r r').bind (·.matchScalar s t)
  | .atomic of, .atomic of' => σ.matchType of of'
  | .array of none, .array of' none => σ.matchType of of'
  | .array of (some n), .array of' (some m) => (σ.matchType of of').bind (·.matchCount n m)
  | .struct name, .struct name' => if name = name' then some σ else none
  | .buffer none, .buffer none => some σ
  | .buffer (some n), .buffer (some m) => σ.matchCount n m
  | .ref space store access, .ref space' store' access' | .ptr space store access, .ptr space' store' access' =>
    (σ.matchSpace space space').bind fun σ => (σ.matchType store store').bind (·.matchAccess access access')
  | .swizzle space of n k, .swizzle space' of' n' k' =>
    (σ.matchSpace space space').bind fun σ => (σ.matchScalar of of').bind fun σ => (σ.matchCount n n').bind (·.matchCount k k')
  | .texture is, .texture is' => σ.matchTexture is is'
  | .sampler, .sampler | .comparisonSampler, .comparisonSampler | .allTypes, .allTypes => some σ
  | .parts of none c, .parts of' none c' => if of = of' ∧ c = c' then some σ else none
  | .parts of (some n) c, .parts of' (some m) c' => if of = of' ∧ c = c' then σ.matchCount n m else none
  | .exchanged of, .exchanged of' => σ.matchType of of'
  | .enumeration is, .enumeration is' => if is = is' then some σ else none
  | _, _ => none

end Substitution

end Shaders.Wgsl
