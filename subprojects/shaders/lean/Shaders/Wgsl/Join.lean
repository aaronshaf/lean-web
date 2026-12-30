import Shaders.Wgsl.Convert

/-!
# Values that can be others

What a value is when it is one of several that are allowed: the one that is taken, with bounds that have the others too.
-/

namespace Shaders.Wgsl

open Raster.Real

namespace Approx

/-- The same scalar where any other one of its type is allowed. -/
def unsure (s : Scalar) : Approx → Approx
  | .bool b _ => .bool b false
  | .int n _ _ => .int n s.range.1 s.range.2
  | .float x _ _ => .float x none none

/-- A scalar that is one of two, where the first one is taken. -/
def join (s : Scalar) (a b : Approx) : Approx := match a, b with
  | .bool x isSure, .bool y isSure' => .bool x (isSure && isSure' && x = y)
  | .int n low high, .int _ low' high' => .int n (min low low') (max high high')
  | .float x (some i) _, .float _ (some j) _ => .float x (some (i.hull j)) none
  | .float x _ _, .float _ _ _ => .float x none none
  | a, _ => a.unsure s

end Approx

namespace Value

mutual
/-- A value of which every scalar can be any one of its type. -/
def unsure : Value → Value
  | .scalar s x => .scalar s (x.unsure s)
  | .vec s all => .vec s (all.map (·.unsure s))
  | .mat s columns => .mat s (columns.map (·.map (·.unsure s)))
  | .array all => .array (unsureAll all)
  | .struct members => .struct (unsureMembers members)

def unsureAll : List Value → List Value
  | [] => []
  | v :: rest => unsure v :: unsureAll rest

def unsureMembers : List (String × Value) → List (String × Value)
  | [] => []
  | (name, v) :: rest => (name, unsure v) :: unsureMembers rest
end

mutual
/-- A value that is one of two, where the first one is taken. -/
def join : Value → Value → Value
  | .scalar s x, .scalar _ y => .scalar s (x.join s y)
  | .vec s all, .vec _ other => .vec s ((all.zip other).map fun (x, y) => x.join s y)
  | .mat s columns, .mat _ other => .mat s ((columns.zip other).map fun (a, b) => (a.zip b).map fun (x, y) => x.join s y)
  | .array all, .array other => .array (joinAll all other)
  | .struct members, .struct other => .struct (joinMembers members other)
  | v, _ => v.unsure

def joinAll : List Value → List Value → List Value
  | a :: rest, b :: rest' => join a b :: joinAll rest rest'
  | rest, _ => rest

def joinMembers : List (String × Value) → List (String × Value) → List (String × Value)
  | (name, a) :: rest, (_, b) :: rest' => (name, join a b) :: joinMembers rest rest'
  | rest, _ => rest
end

end Value

end Shaders.Wgsl
