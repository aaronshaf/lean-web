import Ecma.Gen.Es2026.Clauses.SourceText
import Ecma.Lower.Program
import Ecma.Machine.Run
import EcmaEngine.Model
import Web.Gen.Infra.R202607.Program
import Web.Laws

/-!
# Running the algorithms of the Infra Standard on examples

A case runs the steps that `spec-data/infra/` has for a definition, with the host of a page for what is no step (`BytesOf`,
`ByteSequenceOf`), and compares what they give with what the text says of these arguments: its own examples where it has some, and otherwise the
edges of its words. A value is written as the text writes it: `.xs [1, 2]` is « 1, 2 », `.m [(.s "a", 1)]` is «[ "a" → 1 ]». `InfraTest.lean` and
`InfraListsTest.lean` have the cases.
-/

namespace Web.InfraTest

open Ecma Machine Notation

abbrev M : Model := EcmaEngine.model .v8

/-- A value of an example. -/
inductive V where
  | n (i : Int)
  /-- A Number of the language. -/
  | num (i : Int)
  | b (b : Bool)
  | s (units : Utf16)
  /-- A byte sequence. -/
  | bs (bytes : List Nat)
  | e (name : Name)
  | null
  | xs (items : List V)
  /-- An ordered map. -/
  | m (entries : List (V × V))
  /-- A struct with its name. -/
  | r (name : Name) (items : List (Name × V))
  /-- An algorithm by its name. -/
  | f (name : Name)
  /-- Something else, or nothing. -/
  | other
  /-- The run stops, or there is none: no algorithm has this name, or it takes other arguments. -/
  | stops (why : Stop)
  /-- The run has not ended after all the steps that it may take. -/
  | goesOn
deriving Repr

instance (i : Nat) : OfNat V i := ⟨.n i⟩

mutual
/-- Whether two are the same value. -/
def same : V → V → Bool
  | .n i, .n j | .num i, .num j => decide (i = j)
  | .b x, .b y => decide (x = y)
  | .s x, .s y => decide (x = y)
  | .bs xs, .bs ys => decide (xs = ys)
  | .e x, .e y | .f x, .f y => decide (x = y)
  | .null, .null | .other, .other => true
  | .xs vs, .xs ws => sameAll vs ws
  | .m vs, .m ws => sameEntries vs ws
  | .r x vs, .r y ws => decide (x = y) && sameItems vs ws
  | .stops w, .stops w' => decide (w = w')
  | .goesOn, .goesOn => true
  | _, _ => false

def sameAll : List V → List V → Bool
  | [], [] => true
  | v :: vs, w :: ws => same v w && sameAll vs ws
  | _, _ => false

def sameEntries : List (V × V) → List (V × V) → Bool
  | [], [] => true
  | (k, v) :: vs, (l, w) :: ws => same k l && same v w && sameEntries vs ws
  | _, _ => false

def sameItems : List (Name × V) → List (Name × V) → Bool
  | [], [] => true
  | (k, v) :: vs, (l, w) :: ws => decide (k = l) && same v w && sameItems vs ws
  | _, _ => false
end

mutual
/-- The value in a store. -/
def make : V → M.Store → Value M × M.Store
  | .n i, σ => (.math (.int i), σ)
  | .num i, σ => (.num (M.numOf (.int i)), σ)
  | .b b, σ => (.bool b, σ)
  | .s u, σ => (.str (M.strLit u), σ)
  | .bs bytes, σ => (.text (M.strOfUnits bytes), σ)
  | .e name, σ => (.enum name, σ)
  | .null, σ => (.null, σ)
  | .xs items, σ => match makeAll items σ with
    | (vs, σ) => match M.alloc σ n%"List" [] with
      | (r, σ) => (.list r, M.setElems σ r vs)
  | .m entries, σ => match makeEntries entries σ with
    | (vs, σ) => match M.alloc σ n%"List" [] with
      | (l, σ) => match M.alloc (M.setElems σ l vs) n%"ordered map" [(n%"entries", .list l)] with
        | (r, σ) => (.record r, σ)
  | .r name items, σ => match makeItems items σ with
    | (fs, σ) => match M.alloc σ name fs with
      | (r, σ) => (.record r, σ)
  | .f name, σ => (.alg name, σ)
  | .other, σ | .stops _, σ | .goesOn, σ => (.absent, σ)

def makeAll : List V → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | v :: vs, σ => match make v σ with
    | (w, σ) => match makeAll vs σ with
      | (ws, σ) => (w :: ws, σ)

def makeEntries : List (V × V) → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | (k, v) :: es, σ => match make k σ with
    | (k, σ) => match make v σ with
      | (v, σ) => match M.alloc σ n%"map entry" [(n%"key", k), (n%"value", v)] with
        | (r, σ) => match makeEntries es σ with
          | (ws, σ) => (.record r :: ws, σ)

def makeItems : List (Name × V) → M.Store → List (Name × Value M) × M.Store
  | [], σ => ([], σ)
  | (f, v) :: is, σ => match make v σ with
    | (w, σ) => match makeItems is σ with
      | (fs, σ) => ((f, w) :: fs, σ)
end

/-- What a value is, as deep as `fuel`. -/
def show_ (σ : M.Store) : (fuel : Nat) → Value M → V
  | 0, _ => .other
  | _ + 1, .math (.int i) => .n i
  | _ + 1, .num x => match Prim.intOfNum x with
    | some i => .num i
    | none => .other
  | _ + 1, .bool b => .b b
  | _ + 1, .str s => .s (.ofUnits (M.strUnits s))
  | _ + 1, .text s => .bs (M.strUnits s)
  | _ + 1, .enum name => .e name
  | _ + 1, .null => .null
  | fuel + 1, .list r => .xs ((M.elems σ r).map (show_ σ fuel))
  | fuel + 1, .record r => match M.kind σ r, M.field σ r n%"entries" with
    | some k, .list l => match Nat.beq k n%"ordered map" with
      | true => .m ((M.elems σ l).map fun
        | .record e => (show_ σ fuel (M.field σ e n%"key"), show_ σ fuel (M.field σ e n%"value"))
        | _ => (.other, .other))
      | false => .other
    | some k, _ => .r k ((M.fields σ r).map fun (f, v) => (f, show_ σ fuel v))
    | none, _ => .other
  | _, _ => .other

/-- Algorithms that the cases give to those of Infra: a condition that an item can meet, one for an entry of a map, and a less than algorithm for
two entries. -/
def given : List Alg :=
  let key (x : Name) : Expr := .field (.var x) n%"key"
  let answers (c : Cond) : List Step := [.if_ 1 c [.return_ 0x0100 (.lit (.bool true))] [], .return_ 2 (.lit (.bool false))]
  [{ id := n%"IsTwo", clause := n%"case", params := [{ name := n%"item" }], body := .steps (answers (.is (.var n%"item") (.lit (.math 2 1)))) },
   { id := n%"HasTheKeyA", clause := n%"case", params := [{ name := n%"entry" }], body := .steps (answers (.is (key n%"entry") (.lit (.string u%"a")))) },
   { id := n%"HasALowerKey", clause := n%"case", params := [{ name := n%"a" }, { name := n%"b" }],
     body := .steps (answers (.compare .lt (key n%"a") (key n%"b"))) }]

/-- Infra's program with what it calls of ECMA-262's §11.1, with the algorithms of the cases, and with a tuple of two names (`[parents]` in a
phrasebook). -/
def program : Machine.Program :=
  let infra := Gen.Infra.R202607.program
  let language := [Ecma.Gen.Es2026.«StringToCodePoints», Ecma.Gen.Es2026.«CodePointsToString», Ecma.Gen.Es2026.«CodePointAt»,
    Ecma.Gen.Es2026.«UTF16EncodeCodePoint», Ecma.Gen.Es2026.«UTF16SurrogatePairToCodePoint»]
  lower { infra with
    algs := .ofEntries ((language ++ given).map (fun a => (a.id, a)) ++ infra.algs.toList)
    schemas := .ofEntries [(n%"boundary point", { id := n%"boundary point", parent := some n%"tuple" })] }
    { parse := fun _ _ _ _ => .error .limit }

def host : HostOps M := (Web.host M).toOps

def page : host.State := ({} : Web.State M)

/-- What an algorithm of Infra returns, and what its arguments are afterwards; or why it stops. -/
def run (alg : Name) (args : List V) : V × List V :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll args σ with
    | (vs, σ) => match activate program alg vs σ with
      | .error why => (.stops why, [])
      | .ok (frame, σ) => match Machine.run 100000 program host ⟨[frame], [], agent, σ, page, 0⟩ [] with
        | .done v c _ => (show_ c.store 8 v, vs.map (show_ c.store 8))
        | .stop why _ _ => (.stops why, [])
        | _ => (.goesOn, [])

def gives (alg : Name) (args : List V) : V := (run alg args).1

def T : V := .b true
def F : V := .b false

/-- Whether each algorithm gives what is written beside it. -/
def agree (cases : List (Name × List V × V)) : Bool := cases.all fun (alg, args, result) => same (gives alg args) result

/-- Whether each algorithm leaves its arguments like this. -/
def leaves (cases : List (Name × List V × List V)) : Bool := cases.all fun (alg, args, after) => sameAll (run alg args).2 after

end Web.InfraTest
