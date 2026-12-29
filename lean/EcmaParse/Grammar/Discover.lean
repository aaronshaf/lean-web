import EcmaParse.Grammar.Compile
import Std.Data.HashMap

/-!
# Numbering a grammar

`discover` finds every instance that the goals can reach and gives numbers to instances, input
elements, restrictions and runs of code points. Nothing relies on it being right: `compile` checks
every number it uses. It runs when a grammar is compiled, not when a program is parsed.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Discover

/-- What has been found so far. -/
structure State where
  insts : Array (Name × Nat) := #[]
  instIds : Std.HashMap (Name × Nat) Nat := {}
  elems : Array Elem := #[]
  elemIds : Std.HashMap Nat Nat := {}
  checks : Array Check := #[]
  checkIds : Std.HashMap Nat Nat := {}
  texts : Array (List Nat) := #[]
  /-- What cannot be compiled, and why. -/
  problems : Array String := #[]

def addInst (s : State) (nt : Name) (mask : Nat) : State :=
  if s.instIds.contains (nt, mask) then s
  else { s with insts := s.insts.push (nt, mask), instIds := s.instIds.insert (nt, mask) s.insts.size }

def addElem (s : State) (e : Elem) : State :=
  if s.elemIds.contains e.key then s
  else { s with elems := s.elems.push e, elemIds := s.elemIds.insert e.key s.elems.size }

def addCheck (s : State) (c : Check) : State :=
  if s.checkIds.contains c.key then s
  else { s with checks := s.checks.push c, checkIds := s.checkIds.insert c.key s.checks.size }

def addPart (G : Prods) (env : Name → Bool) (s : State) : Part → State
  | .elem e => addElem s e
  | .text cs =>
    let s := cs.foldl (fun s c => addElem s (.char c)) s
    if s.texts.contains cs then s else { s with texts := s.texts.push cs }
  | .check c =>
    -- a restriction can ask for a nonterminal that nothing else refers to
    let s := match c with
      | .notAhead nt mask => addInst s nt mask
      | _ => s
    addCheck s c
  | .opt p => addPart G env s p
  | .inst nt args =>
    match G.find? nt with
    | none => { s with problems := s.problems.push s!"{Name.toString nt} has no production" }
    | some p => addInst s nt (argMask env args p.params)

/-- Look at the alternatives of the instances from number `i` on; new ones join the end. -/
def explore (G : Prods) (lv : Level) : Nat → Nat → State → State
  | 0, _, s => { s with problems := s.problems.push "too many instances" }
  | f + 1, i, s =>
    match s.insts[i]? with
    | none => s
    | some (nt, mask) =>
      match G.find? nt with
      | none => explore G lv f (i + 1)
          { s with problems := s.problems.push s!"{Name.toString nt} has no production" }
      | some p =>
        let env := isSet p.params mask
        explore G lv f (i + 1) <| p.alternatives.foldl (fun s a =>
          if available env a.guards then
            match readAlternative G lv p mask a with
            | none => { s with problems := s.problems.push s!"{Name.toString a.id} is of a form the parser does not read" }
            | some ps => ps.foldl (addPart G env) s
          else s) s

/-- The tree of a part that matches nothing, if it can. -/
def emptyPart (G : Prods) (s : State) (empties : Std.HashMap Nat Raw) (env : Name → Bool) :
    Part → Option Raw
  | .opt _ => some .absent
  | .inst nt args =>
    match G.find? nt with
    | none => none
    | some p => s.instIds[(nt, argMask env args p.params)]?.bind (empties[·]?)
  | _ => none

/-- One more round of finding the instances that can match nothing. -/
def emptyRound (G : Prods) (lv : Level) (s : State) (empties : Std.HashMap Nat Raw) :
    Std.HashMap Nat Raw :=
  (List.range s.insts.size).foldl (fun empties i =>
    if empties.contains i then empties
    else
      match s.insts[i]? with
      | none => empties
      | some (nt, mask) =>
        match G.find? nt with
        | none => empties
        | some p =>
          p.alternatives.foldl (fun (empties : Std.HashMap Nat Raw) a =>
            match (readAlternative G lv p mask a).bind
                (allSome (emptyPart G s empties (isSet p.params mask))) with
            | some ks => empties.insert i (.node a.id mask ks)
            | none => empties) empties) empties

/-- The instances that a production of each instance can end with. -/
def lasts (G : Prods) (lv : Level) (s : State) (i : Nat) : List Nat :=
  match s.insts[i]? with
  | none => []
  | some (nt, mask) =>
    match G.find? nt with
    | none => []
    | some p =>
      let env := isSet p.params mask
      p.alternatives.filterMap fun a =>
        match (readAlternative G lv p mask a).bind List.getLast? with
        | some (.inst nt args) | some (.opt (.inst nt args)) =>
          (G.find? nt).bind fun p => s.instIds[(nt, argMask env args p.params)]?
        | _ => none

/-- Every instance that `todo` leads to by `next`. -/
def reach (next : Nat → List Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | f + 1, a :: todo, seen =>
    if seen.contains a then reach next f todo seen else reach next f (next a ++ todo) (a :: seen)

/-- The map with these entries. -/
def nameMap {α : Type} (entries : List (Nat × α)) : NameMap α :=
  .ofSorted (entries.mergeSort fun a b => Nat.ble a.1 b.1)

end Discover

open Discover in
/-- Number everything that the goals, each a nonterminal with its set parameters, can reach.
Problems are reported, and the grammar is then not compiled. -/
def discover (G : Prods) (lv : Level) (goals : List (Name × Nat)) : Except (Array String) Tables :=
  let s := explore G lv (2 ^ 20) 0 (goals.foldl (fun s (nt, mask) => addInst s nt mask) {})
  if s.problems.isEmpty then
    let empties := (List.range 32).foldl (fun e _ => emptyRound G lv s e) {}
    let n := s.insts.size
    let next := (Array.range n).map (lasts G lv s)
    -- Right recursion is as deep as the text is long: comments and strings of code points, and chains of `a => a => …` or
    -- `1 ? 1 : …` of tokens.
    let tail := (List.range n).foldl (fun m i =>
      if (reach (fun i => next.getD i []) (2 ^ 16) (next.getD i []) []).contains i then m ||| (1 <<< i) else m) 0
    let byName := (List.range n).foldl (fun (m : Std.HashMap Name (List (Nat × Nat))) i =>
      match s.insts[i]? with
      | some (nt, mask) => m.insert nt ((m.getD nt []) ++ [(mask, i)])
      | none => m) {}
    .ok {
      insts := .ofList s.insts.toList
      elems := s.elems.toList
      checks := s.checks.toList
      texts := s.texts.toList
      empties := empties.toList.foldl (fun t (i, r) => t.set i r) .nil
      size := n
      instIds := nameMap byName.toList
      elemIds := nameMap s.elemIds.toList
      checkIds := nameMap s.checkIds.toList
      tail }
  else .error s.problems

end EcmaParse
