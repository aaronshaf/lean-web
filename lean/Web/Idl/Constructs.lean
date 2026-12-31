import Web.Idl.Attributes

/-!
# What each thing has that some fragments declare

A definition of the fragments is what somebody wrote; a **construct** is what Web IDL's steps ask about: an interface, a callback interface or a namespace, with
the members of all its definitions and of the mixins that it includes, each with its place of declaration (§2.2, §2.3), and sorted by their kinds as the steps want
them (“regular attributes”, “unforgeable regular operations”, …). `Records.lean` puts them into the store, where the steps read them.

Everything here is a function of the fragments, so that a theorem can say what a program finds: `every_member_is_there` says that each member that the fragments declare for an
interface is in exactly one of these lists.
-/

namespace Web.Idl

/-- Where a member stands: in which definition, which can be partial, or a mixin's, and for which interface it is a copy (“as if a copy of each member had been made”, §2.3). -/
structure Place where
  /-- the definition that has the member -/
  part : Part
  /-- the interface, callback interface or namespace that has the copy -/
  host : Text

/-- A member with its place. -/
structure Placed where
  place : Place
  member : Member

namespace Placed

def identifier (one : Placed) : Text := one.member.identifier
def isUnforgeable (one : Placed) : Bool := has t%"LegacyUnforgeable" one.member.extended
def isStatic (one : Placed) : Bool := Rules.isStatic one.member

/-- What kind of member one is, for the lists of an interface. Every member is of one kind, so none is in two lists and none is forgotten. -/
inductive Sort_ where
  | constant
  | regularAttribute
  | staticAttribute
  | regularOperation
  | staticOperation
  /-- a getter, a setter or a deleter without an identifier (§2.5.6): only the internal methods of an object use it -/
  | special
  | constructor
  | stringifier
  | iterable
  | asyncIterable
  | maplike
  | setlike
deriving DecidableEq, Repr

def sort (one : Placed) : Sort_ := match one.member.kind with
  | .constant .. => .constant
  | .attribute _ _ _ _ true => .staticAttribute
  | .attribute _ _ _ _ false => .regularAttribute
  | .operation _ _ _ static => match static, one.member.identifier with
    | true, _ => .staticOperation
    | false, [] => .special
    | false, _ => .regularOperation
  | .constructor _ => .constructor
  | .stringifier => .stringifier
  | .iterable .. => .iterable
  | .asyncIterable .. => .asyncIterable
  | .maplike .. => .maplike
  | .setlike .. => .setlike

end Placed

/-- What is declared under a name and has members, but for mixins, which are no things of their own: “Interface mixins … do not create types” (§2.3). -/
structure Construct where
  /-- ~interface~, ~callback interface~ or ~namespace~ -/
  kind : Holder
  identifier : Text
  /-- its definition that is not partial -/
  part : Part
  members : List Placed

namespace Construct

/-- The members of one kind, in the order of the declarations: “The order that members appear in has significance for property enumeration” (§2.2). -/
def of (c : Construct) (sort : Placed.Sort_) : List Placed := c.members.filter fun one => decide (one.sort = sort)

/-- The operations and attributes are all in the list of the regular ones, and the unforgeable ones in one of their own besides (§3.7.6, §3.7.7). -/
def unforgeable (c : Construct) (sort : Placed.Sort_) : List Placed := (c.of sort).filter (·.isUnforgeable)

/-- The extended attributes of the whole of it: [`Global`] and the others that say something of an interface stand on its definition that is not partial, and
no partial one may have them (§3.3), but for [`Exposed`], [`SecureContext`] and [`CrossOriginIsolated`], which are about the members of that part. -/
def extended (c : Construct) : List Extended := c.part.extended

end Construct

/-- The members of something with its place for each: its own, and then those of its mixins in the order of the `includes` statements. -/
def placed (all : Fragments) (kind : Holder) (name : Text) : List Placed :=
  let own := membersIn (partsOf all kind name)
  let mixed := match kind with
    | .interface => (mixinsOf all name).flatMap fun mixin => membersIn (partsOf all .mixin mixin)
    | _ => []
  (own ++ mixed).map fun (part, member) => ⟨⟨part, name⟩, member⟩

/-- The constructs of a kind, in the order in which their definitions stand. -/
def constructsOf (all : Fragments) (kind : Holder) : List Construct :=
  (parts all).filterMap fun part => match part.isPartial, part.kind == kind with
    | false, true => some { kind, identifier := part.identifier, part, members := placed all kind part.identifier }
    | _, _ => none

/-- An interface by its name. -/
def interfaceNamed (all : Fragments) (name : Text) : Option Construct := (constructsOf all .interface).find? fun c => c.identifier.is name

/-! ## Texts from before today's Web IDL

A text that has not changed for years has the IDL of its time. Today's Web IDL has no meaning for two things in it, and the next version of such a text says what they are now
(`docs/spec-issues/idl-of-its-time.md`): an interface without [`Exposed`] is one of a window's, for a worker had only those that said so, and `void` is the type that is called `undefined`. Nothing that
today's Web IDL has a meaning for is changed. -/

mutual
/-- `void` is `undefined`. No type has this name today: the grammar takes it for an identifier. -/
def Ty.ofItsTime : Ty → Ty
  | .named name a => if name.is t%"void" then .plain t%"undefined" a else .named name a
  | .plain words a => .plain words a
  | .nullable inner a => .nullable inner.ofItsTime a
  | .union members a => .union (typesOfTheirTime members) a
  | .generic word arguments a => .generic word (typesOfTheirTime arguments) a

def typesOfTheirTime : List Ty → List Ty
  | [] => []
  | one :: more => one.ofItsTime :: typesOfTheirTime more
end

def Member.ofItsTime (one : Member) : Member := match one.kind with
  | .operation type arguments specials static => { one with kind := .operation type.ofItsTime arguments specials static }
  | _ => one

/-- An interface that says nowhere where it is exposed is exposed on windows. A callback interface without constants need not say it. -/
def Part.ofItsTime (part : Part) : Part :=
  let extended := match part.isPartial, part.kind, has t%"Exposed" part.extended with
    | false, .interface, false => part.extended ++ [.mk t%"Exposed" (.identifier t%"Window")]
    | _, _, _ => part.extended
  { part with extended, members := part.members.map Member.ofItsTime }

/-- Fragments with the meaning that they had when they were written. -/
def ofItsTime (all : Fragments) : Fragments := all.map fun
  | .holder part => .holder part.ofItsTime
  | .callbackFunction name returns arguments extended => .callbackFunction name returns.ofItsTime arguments extended
  | other => other

/-- Where every interface says where it is exposed, none gets another exposure. -/
theorem exposure_is_kept (part : Part) (h : has t%"Exposed" part.extended = true) : part.ofItsTime.extended = part.extended := by
  simp only [Part.ofItsTime, h]
  split <;> simp_all

/-! ## Nothing is lost -/

/-- spec 020 FR2 (Web IDL §2.2, §2.3): the members of an interface are those of its definitions, the partial ones among them, and a copy of those of each mixin that it
includes, and no others. -/
theorem members_are_those_declared (all : Fragments) (name : Text) :
    (placed all .interface name).map (fun one => (one.place.part, one.member)) = membersOfInterface all name := by
  simp [placed, membersOfInterface, Function.comp_def]

/-- A copy knows which interface it is a copy for. -/
theorem copies_know_their_host (all : Fragments) (kind : Holder) (name : Text) : ∀ one ∈ placed all kind name, one.place.host = name := by
  intro one h
  simp only [placed, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

/-- Every kind of member. -/
def Placed.Sort_.all : List Placed.Sort_ :=
  [.constant, .regularAttribute, .staticAttribute, .regularOperation, .staticOperation, .special, .constructor, .stringifier, .iterable, .asyncIterable, .maplike, .setlike]

theorem Placed.Sort_.all_mem (s : Placed.Sort_) : s ∈ Placed.Sort_.all := by cases s <;> decide

theorem Placed.Sort_.all_nodup : Placed.Sort_.all.Nodup := by decide

/-- spec 020 FR2 (Web IDL §2.2): **every member that the fragments declare for an interface is in the list of one kind, and only in that one.** What Web IDL's steps make
for an interface goes through these lists, so nothing that is declared is left out without a word, and nothing is made twice. -/
theorem every_member_is_there (c : Construct) (one : Placed) (h : one ∈ c.members) :
    ∃ s ∈ Placed.Sort_.all, one ∈ c.of s ∧ ∀ s', one ∈ c.of s' → s' = s := by
  refine ⟨one.sort, Placed.Sort_.all_mem _, ?_, ?_⟩
  · simp [Construct.of, h]
  · intro s' h'
    simp only [Construct.of, List.mem_filter, decide_eq_true_eq] at h'
    exact h'.2.symm

/-- And the other way: what is in a list is a member of the interface. -/
theorem nothing_else_is_there (c : Construct) (s : Placed.Sort_) (one : Placed) (h : one ∈ c.of s) : one ∈ c.members :=
  (List.mem_filter.mp h).1

/-- The members of a kind stand in the order in which they are declared: the list is the declarations with others left out. -/
theorem order_is_that_of_the_declarations (c : Construct) (s : Placed.Sort_) : (c.of s).Sublist c.members := List.filter_sublist

end Web.Idl
