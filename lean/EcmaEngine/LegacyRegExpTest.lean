import EcmaEngine.ProgramOfProposalsTest

/-!
# What RegExp Legacy Features says of the last match

`RegExp.$1` and its companions: their objects, their slots and who writes these. The kernel looks at the program that has all proposals, as `ProposalsTest` does for the newer ones; what legacy
reflection features for functions says is in `LegacyTest`. -/

namespace EcmaEngine.ProposalsTest

open Ecma Ecma.Notation Everywhere RealmTest

/-- The internal slots of %RegExp% that have the last match. -/
def lastMatch : List Name := [n%"RegExpInput", n%"RegExpLastMatch", n%"RegExpLastParen", n%"RegExpLeftContext", n%"RegExpRightContext", n%"RegExpParen1", n%"RegExpParen2", n%"RegExpParen3",
  n%"RegExpParen4", n%"RegExpParen5", n%"RegExpParen6", n%"RegExpParen7", n%"RegExpParen8", n%"RegExpParen9"]

/-- spec 010 FR10 (`sec-regexp-constructor` of RegExp Legacy Features): "The %RegExp% intrinsic object … has the following additional internal slots", and "The initial value of all these internal slots is the
empty String"; the one slot more is JavaScriptCore's (`multiline-in-javascriptcore`). -/
theorem slots_of_the_last_match :
    ((program.intrinsics.find? n%"RegExp").map fun i => i.slots.map fun (f, v) => (f, match v with | .lit v => some v | _ => none)) =
      some (lastMatch.map (·, some (.string u%"")) ++ [(n%"RegExpMultiline", some (.bool false))]) := by
  decide +kernel

/-- The accessors that the text gives %RegExp%, each with the slot that its getter reads, and whether it has a setter. -/
def accessors : List (Utf16 × Name × Bool) := [(u%"input", n%"RegExpInput", true), (u%"$_", n%"RegExpInput", true), (u%"lastMatch", n%"RegExpLastMatch", false), (u%"$&", n%"RegExpLastMatch", false),
  (u%"lastParen", n%"RegExpLastParen", false), (u%"$+", n%"RegExpLastParen", false), (u%"leftContext", n%"RegExpLeftContext", false), (u%"$`", n%"RegExpLeftContext", false),
  (u%"rightContext", n%"RegExpRightContext", false), (u%"$'", n%"RegExpRightContext", false), (u%"$1", n%"RegExpParen1", false), (u%"$2", n%"RegExpParen2", false),
  (u%"$3", n%"RegExpParen3", false), (u%"$4", n%"RegExpParen4", false), (u%"$5", n%"RegExpParen5", false), (u%"$6", n%"RegExpParen6", false), (u%"$7", n%"RegExpParen7", false),
  (u%"$8", n%"RegExpParen8", false), (u%"$9", n%"RegExpParen9", false)]

/-- The slots that the steps of a function ask GetLegacyRegExpStaticProperty for. -/
def readBy (f : FunctionObject) : List Name := ((program.algs.find? f.alg).map fun a => found { expr := fun
  | .call n%"GetLegacyRegExpStaticProperty" [.lit (.intrinsic n%"RegExp"), .thisValue, .lit (.field x)] => [x]
  | _ => [] } a).getD []

/-- spec 010 FR10 (`additional-properties-of-the-regexp-constructor` of RegExp Legacy Features): "All the below properties are accessor properties who have the attributes { [[Enumerable]]: *false*, [[Configurable]]:
*true* }. Moreover, for the properties whose setter is not explicitely defined, the [[Set]] attribute is set to *undefined*": the 19 properties, each with the slot that it shows. The other two accessors are
JavaScriptCore's. -/
theorem properties_of_the_last_match :
    (((program.intrinsics.find? n%"RegExp").map (·.properties)).getD []).filterMap (fun
      | .accessor (.string k) (some g) s e c => some (k, match g with | .function f => readBy f | .lit (.intrinsic x) => ((program.intrinsics.find? x).map fun i => match i.kind with | .function f => readBy f | _ => []).getD [] | _ => [], s.isSome, e, c)
      | _ => none) = accessors.map fun (k, x, s) => (k, [x], s, false, true) := by
  decide +kernel

/-- The algorithms that call an operation. -/
def callersOf (f : Name) : List Name := ((algs program).filter fun a => (UsesTest.usesOf a).contains (UsesTest.use .calls f)).map (·.id)

/-- The steps that write a field whose name is worked out. -/
def writesByName : Look Unit := { step := fun
  | .set _ (.prim .fieldNamed _) _ | .act _ .setFieldNamed _ => [()]
  | _ => [] }

/-- Who writes a slot of the last match by its name. -/
def writers : List Name := [n%"UpdateLegacyRegExpStaticProperties", n%"SetLegacyRegExpParen", n%"EmptyLegacyRegExpSlots", n%"FixLegacyProperties"]

/-- Whether an algorithm writes none of the slots, or is one of the four. -/
def writesOne (a : Alg) : Bool := writers.contains a.id || (UsesTest.usesOf a).all fun u => !(lastMatch.map (UsesTest.use .sets)).contains u

theorem onlyWriters : ∀ a ∈ algs program, writesOne a = true := by by_parts

theorem byName : ∀ a ∈ algs program, ((found writesByName a).length != 0) == [n%"SetLegacyRegExpStaticProperty"].contains a.id := by by_parts

/-- The operations that write the slots, each with who calls it. -/
def callers : List (Name × List Name) := [(n%"SetLegacyRegExpStaticProperty", [n%"%set RegExp.$_%", n%"%set RegExp.input%"]), (n%"SetLegacyRegExpParen", [n%"UpdateLegacyRegExpStaticProperties"]),
  (n%"EmptyLegacyRegExpSlots", [n%"InvalidateLegacyRegExpStaticProperties"]), (n%"FixLegacyProperties", [n%"CreateIntrinsics"]),
  (n%"UpdateLegacyRegExpStaticProperties", [n%"RegExpBuiltinExec", n%"%RegExp.prototype [ Symbol.replace ]%"]), (n%"InvalidateLegacyRegExpStaticProperties", [n%"RegExpBuiltinExec"])]

theorem allCallers : ∀ a ∈ algs program, (callers.all fun (f, who) => (UsesTest.usesOf a).contains (UsesTest.use .calls f) == who.contains a.id) = true := by by_parts

/-- The callers are named in the order of the program. -/
theorem inOrder : callers.all (fun (_, who) => decide (((algs program).filter fun a => who.contains a.id).map (·.id) = who)) = true := by decide +kernel

/-- spec 010 FR10 (`legacy-regexp-features-in-javascript` of RegExp Legacy Features): "The values returned by those properties are updated each time a successful match is done": the steps that write the slots are those of
the three operations that the text has for it, each with what our own steps do for one of its sentences, and those that make them in SpiderMonkey. The third of them, which writes a slot by its name, is for the two
setters. What calls the other two is RegExpBuiltinExec, behind a match, and `replace` where an engine shows one match after the other (`replace-one-by-one`). -/
theorem the_last_match_is_written_by_a_match :
    lastMatch.all (fun f => ((algs program).filter fun a => (UsesTest.usesOf a).contains (UsesTest.use .sets f)).all fun a =>
      [n%"UpdateLegacyRegExpStaticProperties", n%"SetLegacyRegExpParen", n%"EmptyLegacyRegExpSlots", n%"FixLegacyProperties"].contains a.id) = true ∧
    ((algs program).filter fun a => (found writesByName a).length != 0).map (·.id) = [n%"SetLegacyRegExpStaticProperty"] ∧
    callersOf n%"SetLegacyRegExpStaticProperty" = [n%"%set RegExp.$_%", n%"%set RegExp.input%"] ∧
    callersOf n%"SetLegacyRegExpParen" = [n%"UpdateLegacyRegExpStaticProperties"] ∧ callersOf n%"EmptyLegacyRegExpSlots" = [n%"InvalidateLegacyRegExpStaticProperties"] ∧
    callersOf n%"FixLegacyProperties" = [n%"CreateIntrinsics"] ∧
    callersOf n%"UpdateLegacyRegExpStaticProperties" = [n%"RegExpBuiltinExec", n%"%RegExp.prototype [ Symbol.replace ]%"] ∧
    callersOf n%"InvalidateLegacyRegExpStaticProperties" = [n%"RegExpBuiltinExec"] := by
  have h (f : Name) (hf : f ∈ lastMatch) : ((algs program).filter fun a => (UsesTest.usesOf a).contains (UsesTest.use .sets f)).all (fun a => writers.contains a.id) = true := by
    refine List.all_eq_true.mpr fun a ha => ?_
    obtain ⟨ha, hu⟩ := List.mem_filter.mp ha
    have hw := onlyWriters a ha
    simp only [writesOne, Bool.or_eq_true] at hw
    rcases hw with hw | hw
    · exact hw
    · have no := List.all_eq_true.mp hw _ (List.contains_iff_mem.mp hu)
      rw [List.contains_iff_mem.mpr (List.mem_map_of_mem hf)] at no
      exact absurd no Bool.false_ne_true
  have c (f : Name) (out : List Name) (hf : (f, out) ∈ callers) : callersOf f = out := by
    refine ids_eq (fun a ha => ?_) (List.all_eq_true.mp inOrder (f, out) hf |> of_decide_eq_true)
    exact List.all_eq_true.mp (allCallers a ha) (f, out) hf
  exact ⟨List.all_eq_true.mpr h, ids_eq byName (by decide +kernel), c _ _ (by decide), c _ _ (by decide), c _ _ (by decide), c _ _ (by decide), c _ _ (by decide), c _ _ (by decide)⟩

end EcmaEngine.ProposalsTest
