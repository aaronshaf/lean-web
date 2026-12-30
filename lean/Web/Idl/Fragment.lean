import Web.Idl.Parse

/-!
# What an IDL fragment declares

The definitions of a fragment as data, made from its parse tree: each has its identifier, its members with their types, and its extended attributes with
the form that each is in (Web IDL §2). `Rules.lean` has what the text requires of them.
-/

namespace Web.Idl

open Ecma

/-- An identifier or the value of a string, as scalar values. -/
abbrev Text := List Nat

/-- `t%"interface"` is a text. -/
syntax:max (name := textLit) "t%" noWs str : term

macro_rules
  | `(t%$s:str) => do
    let units := s.getString.toList.map fun c => Lean.Syntax.mkNumLit (toString c.toNat)
    `(([$(units.toArray),*] : List Nat))

def Text.is (a b : Text) : Bool := startsWith a b && Nat.beq a.length b.length

/-- “… the identifier is the value of the |identifier| token with any leading U+005F (_) removed.” (§2.1) -/
def withoutUnderscore : Text → Text
  | 0x5F :: rest => rest
  | text => text

/-- What a constant or a default value is written as (§2.5.1, §2.5.3). -/
inductive Value where
  | boolean (b : Bool)
  | null
  | undefined
  | integer (written : Text)
  | decimal (written : Text)
  /-- `Infinity`, `-Infinity` or `NaN` -/
  | special (written : Text)
  | string (value : Text)
  /-- `[]` -/
  | emptySequence
  /-- `{}` -/
  | emptyDictionary
deriving DecidableEq, Repr, Inhabited

mutual
/-- A type as it is written, with the extended attributes in front of it (§2.13). -/
inductive Ty where
  /-- `unsigned long long`, `DOMString`, `any`, `ArrayBuffer`: a type that the grammar has a word for -/
  | plain (words : Text) (annotations : List Extended)
  /-- an identifier -/
  | named (identifier : Text) (annotations : List Extended)
  | nullable (inner : Ty) (annotations : List Extended)
  | union (members : List Ty) (annotations : List Extended)
  /-- `sequence<T>`, `record<K, V>`, `Promise<T>`, `FrozenArray<T>`, `ObservableArray<T>`, `async_sequence<T>` -/
  | generic (word : Text) (arguments : List Ty) (annotations : List Extended)

/-- An argument of an operation (§2.5.3). -/
inductive Argument where
  | mk (identifier : Text) (type : Ty) (optional variadic : Bool) (default : Option Value) (extended : List Extended)

/-- An extended attribute, in one of the forms of §2.14. -/
inductive Extended where
  | mk (name : Text) (form : Form)

/-- “… is matched against the following grammar symbols to determine which form (or forms) it is in” (§2.14) -/
inductive Form where
  | noArguments
  | arguments (list : List Argument)
  | identifier (identifier : Text)
  | string (value : Text)
  | integer (written : Text)
  | decimal (written : Text)
  | wildcard
  | identifiers (list : List Text)
  | integers (list : List Text)
  /-- a named argument list -/
  | named (identifier : Text) (list : List Argument)
  /-- in none of these forms -/
  | other
end

instance : Inhabited Ty := ⟨.plain [] []⟩

def Extended.name : Extended → Text | .mk name _ => name
def Extended.form : Extended → Form | .mk _ form => form
def Argument.identifier : Argument → Text | .mk identifier .. => identifier
def Argument.type : Argument → Ty | .mk _ type .. => type
def Argument.optional : Argument → Bool | .mk _ _ optional .. => optional
def Argument.variadic : Argument → Bool | .mk _ _ _ variadic .. => variadic
def Argument.default : Argument → Option Value | .mk _ _ _ _ default _ => default
def Argument.extended : Argument → List Extended | .mk _ _ _ _ _ extended => extended

/-- What a member is, with what only its kind has (§2.5). -/
inductive MemberKind where
  | constant (type : Ty) (value : Value)
  | attribute (type : Ty) (readOnly inherits stringifier static : Bool)
  /-- `specials` are the special keywords: `getter`, `setter`, `deleter`. -/
  | operation (type : Ty) (arguments : List Argument) (specials : List Text) (static : Bool)
  | constructor (arguments : List Argument)
  /-- `stringifier;` -/
  | stringifier
  | iterable (key : Option Ty) (value : Ty)
  | asyncIterable (key : Option Ty) (value : Ty) (arguments : List Argument)
  | maplike (key value : Ty) (readOnly : Bool)
  | setlike (value : Ty) (readOnly : Bool)

/-- A member. An operation can have no identifier, and then it is empty. -/
structure Member where
  identifier : Text
  kind       : MemberKind
  extended   : List Extended

/-- A member of a dictionary (§2.7). -/
structure DictionaryMember where
  identifier : Text
  type       : Ty
  required   : Bool
  default    : Option Value
  extended   : List Extended

/-- What has members (§2.2, §2.3, §2.4, §2.6). -/
inductive Holder where
  | interface
  | mixin
  | callbackInterface
  | «namespace»
deriving DecidableEq, Repr, Inhabited

/-- One definition of something that has members; a partial one adds some. -/
structure Part where
  kind       : Holder
  isPartial  : Bool
  identifier : Text
  inherits   : Option Text
  members    : List Member
  extended   : List Extended
  /-- which definition it is, among all that are looked at together; `parts` counts them -/
  number     : Nat

/-- One definition of a dictionary (§2.7). -/
structure DictionaryPart where
  isPartial  : Bool
  identifier : Text
  inherits   : Option Text
  members    : List DictionaryMember
  extended   : List Extended

/-- A definition of a fragment (§2). -/
inductive Definition where
  | holder (part : Part)
  | dictionary (part : DictionaryPart)
  | enumeration (identifier : Text) (values : List Text) (extended : List Extended)
  | callbackFunction (identifier : Text) (returns : Ty) (arguments : List Argument) (extended : List Extended)
  | typedef (identifier : Text) (type : Ty) (extended : List Extended)
  /-- `A includes M;` -/
  | includes (interface mixin : Text) (extended : List Extended)

/-! ## From the tree -/

/-- The first token of a tree. -/
def Tree.first (t : Tree) : Option Token := t.tokens.head?

def Tree.text (t : Tree) : Text := (t.first.map (·.text)).getD []

/-- The identifier that a tree has first. -/
def Tree.identifier (t : Tree) : Text := withoutUnderscore t.text

def isWord (t : Tree) (word : Text) : Bool := Text.is t.text word

/-- The items of a list that the grammar writes with commas in front of the others: |Argument| |Arguments|. -/
def commaItems (none more : Name) : (fuel : Nat) → List Tree → List Tree
  | 0, _ => []
  | fuel + 1, trees => match trees with
    | [first, .node alternative kids] => match Nat.beq alternative more, kids with
      | true, [_, next, rest] => first :: commaItems none more fuel [next, rest]
      | _, _ => [first]
    | _ => []

/-- How deep a tree is, so that its readings below end. -/
def Tree.size : Tree → Nat
  | .token _ => 1
  | .node _ kids => 1 + all kids
where
  all : List Tree → Nat
    | [] => 0
    | one :: more => one.size + all more

/-- The value that a |string| token has: “with its leading and trailing U+0022 (") scalar values removed” (§2.5.3). -/
def unquoted (text : Text) : Text := (text.drop 1).dropLast

def valueOf (t : Tree) : Option Value :=
  match t.tokens with
  | [one] => some <| match one.classes with
    | [] =>
      if Text.is one.text t%"true" then .boolean true
      else if Text.is one.text t%"false" then .boolean false
      else if Text.is one.text t%"null" then .null
      else if Text.is one.text t%"undefined" then .undefined
      else .special one.text
    | classes =>
      if classes.any (Nat.beq n%"integer") then .integer one.text
      else if classes.any (Nat.beq n%"decimal") then .decimal one.text
      else .string (unquoted one.text)
  | [open_, _] => some (if Text.is open_.text t%"[" then .emptySequence else .emptyDictionary)
  | _ => none

/-- The words of some tokens with a space between them: `unsigned long long`. -/
def words : List Token → Text
  | [] => []
  | [one] => one.text
  | one :: more => one.text ++ 0x20 :: words more

mutual
/-- The type of a |Type|, a |TypeWithExtendedAttributes| or what they are made of. -/
def typeOf : (fuel : Nat) → (annotations : List Extended) → Tree → Ty
  | 0, _, _ => default
  | fuel + 1, annotations, t => match t with
    | .token one => match one.classes with
      | [] => .plain one.text annotations
      | _ => .named (withoutUnderscore one.text) annotations
    | .node alternative kids =>
      if Nat.beq alternative n%"TypeWithExtendedAttributes.1" then match kids with
        | [extended, type] => typeOf fuel (annotations ++ extendedOf fuel extended) type
        | _ => default
      else if Nat.beq alternative n%"UnionMemberType.1" then match kids with
        | [extended, type] => typeOf fuel (extendedOf fuel extended) type
        | _ => default
      else if Nat.beq alternative n%"UnionType.1" then match kids with
        | [_, one, _, two, more, _] => .union (typeOf fuel [] one :: typeOf fuel [] two :: unionMembers fuel more) annotations
        | _ => default
      else match kids with
        | [only] => typeOf fuel annotations only
        | [type, .node null marks] => match Nat.beq null n%"Null.1", Nat.beq null n%"Null.2" with
          | true, _ => match marks with
            | _ :: _ => .nullable (typeOf fuel [] type) annotations
            | [] => typeOf fuel annotations type
          | false, true => typeOf fuel annotations type
          | false, false => .plain (words t.tokens) annotations
        | word :: _ => match parametersOf fuel kids with
          | [] => .plain (words t.tokens) annotations
          | types =>
            let type := fun annotations => Ty.generic word.text types annotations
            match kids.getLast? with
            | some (.node null (_ :: _)) => match Nat.beq null n%"Null.1" with
              | true => .nullable (type []) annotations
              | false => type annotations
            | _ => type annotations
        | [] => default
/-- The types between `<` and `>`. -/
def parametersOf : (fuel : Nat) → List Tree → List Ty
  | 0, _ => []
  | _, [] => []
  | fuel + 1, mark :: rest => match isWord mark t%"<", rest with
    | true, first :: comma :: more => typeOf fuel [] first :: match isWord comma t%",", more with
      | true, second :: _ => [typeOf fuel [] second]
      | _, _ => []
    | _, _ => parametersOf fuel rest
def unionMembers : (fuel : Nat) → Tree → List Ty
  | 0, _ => []
  | fuel + 1, t => match t with
    | .node _ [_, type, more] => typeOf fuel [] type :: unionMembers fuel more
    | _ => []
/-- An |ArgumentList|. -/
def argumentsOf : (fuel : Nat) → Tree → List Argument
  | 0, _ => []
  | fuel + 1, t => match t with
    | .node _ kids => argumentsIn fuel (commaItems n%"Arguments.2" n%"Arguments.1" fuel kids)
    | .token _ => []
def argumentsIn : (fuel : Nat) → List Tree → List Argument
  | 0, _ => []
  | _, [] => []
  | fuel + 1, one :: more => argumentOf fuel one :: argumentsIn fuel more
def argumentOf : (fuel : Nat) → Tree → Argument
  | 0, _ => .mk [] default false false none []
  | fuel + 1, t => match t with
    | .node _ [extended, .node alternative kids] =>
      let extended := extendedOf fuel extended
      match kids with
      | [_, type, name, default_] => .mk name.identifier (typeOf fuel [] type) true false (defaultOf default_) extended
      | [type, ellipsis, name] => .mk name.identifier (typeOf fuel [] type) false (!ellipsis.tokens.isEmpty) none extended
      | _ => .mk [] default false (Nat.beq alternative 0) none extended
    | _ => .mk [] default false false none []
/-- An |ExtendedAttributeList|. -/
def extendedOf : (fuel : Nat) → Tree → List Extended
  | 0, _ => []
  | fuel + 1, t => match t with
    | .node _ [_, first, more, _] =>
      extendedIn fuel (commaItems n%"ExtendedAttributes.2" n%"ExtendedAttributes.1" fuel [first, more])
    | _ => []
def extendedIn : (fuel : Nat) → List Tree → List Extended
  | 0, _ => []
  | _, [] => []
  | fuel + 1, one :: more => extendedOne fuel one.tokens :: extendedIn fuel more
/-- An |ExtendedAttribute| in the form that matches its tokens. -/
def extendedOne : (fuel : Nat) → List Token → Extended
  | 0, _ => .mk [] .other
  | fuel + 1, all =>
    let as (goal : Name) : Option (List Tree) := match treeOf goal all with
      | .ok tree => match named all tree with
        | .node _ kids => some kids
        | .token _ => none
      | .error _ => none
    let name := withoutUnderscore ((all.head?.map (·.text)).getD [])
    .mk name <| match all with
    | [_] => .noArguments
    | _ => match as n%"ExtendedAttributeIdent" with
      | some kids => .identifier ((kids[2]?.map Tree.identifier).getD [])
      | none => match as n%"ExtendedAttributeIdentList" with
        | some kids => .identifiers (((kids[3]?.map fun list => list.tokens.filter fun one => !one.classes.isEmpty).getD []).map
            fun one => withoutUnderscore one.text)
        | none => match as n%"ExtendedAttributeWildcard" with
          | some _ => .wildcard
          | none => match as n%"ExtendedAttributeNamedArgList" with
            | some kids => .named ((kids[2]?.map Tree.identifier).getD []) ((kids[4]?.map (argumentsOf fuel)).getD [])
            | none => match as n%"ExtendedAttributeArgList" with
              | some kids => .arguments ((kids[2]?.map (argumentsOf fuel)).getD [])
              | none => match as n%"ExtendedAttributeString" with
                | some kids => .string (unquoted ((kids[2]?.map Tree.text).getD []))
                | none => match as n%"ExtendedAttributeInteger" with
                  | some kids => .integer ((kids[2]?.map Tree.text).getD [])
                  | none => match as n%"ExtendedAttributeDecimal" with
                    | some kids => .decimal ((kids[2]?.map Tree.text).getD [])
                    | none => match as n%"ExtendedAttributeIntegerList" with
                      | some kids => .integers (((kids[3]?.map fun list => list.tokens.filter fun one =>
                          !one.classes.isEmpty).getD []).map (·.text))
                      | none => .other
/-- A |Default|: `= …`. -/
def defaultOf (t : Tree) : Option Value :=
  match t with
  | .node _ [_, value] => valueOf value
  | _ => none
end

/-- The children of a tree, with those in the place of a child that is only a name for others: |ReadWriteAttribute| is an |AttributeRest|. -/
def Tree.kids : Tree → List Tree
  | .token _ => []
  | .node _ kids => kids

/-- An |AttributeRest|: `attribute T name;`. -/
def attributeOf (fuel : Nat) (extended : List Extended) (readOnly inherits stringifier static : Bool) (rest : Tree) : Member :=
  match rest.kids with
  | [_, type, name, _] => ⟨name.identifier, .attribute (typeOf fuel [] type) readOnly inherits stringifier static, extended⟩
  | _ => ⟨[], .attribute default readOnly inherits stringifier static, extended⟩

/-- A |RegularOperation|: `T name(…);`. -/
def operationOf (fuel : Nat) (extended : List Extended) (specials : List Text) (static : Bool) (t : Tree) : Member :=
  match t.kids with
  | [type, .node _ [name, _, arguments, _, _]] =>
    ⟨name.identifier, .operation (typeOf fuel [] type) (argumentsOf fuel arguments) specials static, extended⟩
  | _ => ⟨[], .operation default [] specials static, extended⟩

/-- A member of an interface, a mixin, a callback interface or a namespace. What only names another symbol is that one. -/
def memberOf : (fuel : Nat) → (extended : List Extended) → (readOnly : Bool) → Tree → Member
  | 0, extended, _, _ => ⟨[], .stringifier, extended⟩
  | fuel + 1, extended, readOnly, t =>
    let types := parametersOf fuel t.kids
    let first := types.headD default
    let last := types.getLastD default
    match t with
    | .token _ => ⟨[], .stringifier, extended⟩
    | .node alternative kids =>
      if Nat.beq alternative n%"Const.1" then match kids with
        | [_, type, name, _, value, _] => ⟨name.identifier, .constant (typeOf fuel [] type) ((valueOf value).getD .null), extended⟩
        | _ => ⟨[], .stringifier, extended⟩
      else if Nat.beq alternative n%"AttributeRest.1" then attributeOf fuel extended readOnly false false false t
      else if Nat.beq alternative n%"InheritAttribute.1" then attributeOf fuel extended false true false false (kids.getLastD t)
      else if Nat.beq alternative n%"RegularOperation.1" then operationOf fuel extended [] false t
      else if Nat.beq alternative n%"SpecialOperation.1" then match kids with
        | [special, operation] => operationOf fuel extended [special.text] false operation
        | _ => ⟨[], .stringifier, extended⟩
      else if Nat.beq alternative n%"Constructor.1" then
        ⟨[], .constructor (argumentsOf fuel (kids[2]?.getD t)), extended⟩
      else if Nat.beq alternative n%"Stringifier.1" then match kids with
        | [_, .node _ [marks, rest]] => attributeOf fuel extended (!marks.tokens.isEmpty) false true false rest
        | _ => ⟨[], .stringifier, extended⟩
      else if Nat.beq alternative n%"StaticMember.1" then match kids with
        | [_, .node _ [marks, rest]] => attributeOf fuel extended (!marks.tokens.isEmpty) false false true rest
        | [_, .node _ [operation]] => operationOf fuel extended [] true operation
        | _ => ⟨[], .stringifier, extended⟩
      else if Nat.beq alternative n%"Iterable.1" || Nat.beq alternative n%"AsyncIterable.1" then
        let second := (kids[3]?.map fun more => (more.kids[1]?.map (typeOf fuel [])).toList).getD []
        let (key, value) := match second with
          | value :: _ => (some first, value)
          | [] => (none, first)
        match Nat.beq alternative n%"Iterable.1" with
        | true => ⟨[], .iterable key value, extended⟩
        | false => ⟨[], .asyncIterable key value (((kids[5]?.bind fun list => list.kids[1]?).map (argumentsOf fuel)).getD []), extended⟩
      else if Nat.beq alternative n%"MaplikeRest.1" then ⟨[], .maplike first last readOnly, extended⟩
      else if Nat.beq alternative n%"SetlikeRest.1" then ⟨[], .setlike first readOnly, extended⟩
      else match kids with
        | [only] => memberOf fuel extended readOnly only
        -- `readonly attribute …`, and |OptionalReadOnly| |AttributeRest| of a mixin
        | [marks, rest] => memberOf fuel extended (!marks.tokens.isEmpty) rest
        | _ => ⟨[], .stringifier, extended⟩

/-- The members between the braces: |ExtendedAttributeList| |InterfaceMember| |InterfaceMembers|. -/
def membersOf : (fuel : Nat) → Tree → List Member
  | 0, _ => []
  | fuel + 1, t => match t.kids with
    | [extended, one, more] => memberOf fuel (extendedOf fuel extended) false one :: membersOf fuel more
    | _ => []

def dictionaryMembersOf : (fuel : Nat) → Tree → List DictionaryMember
  | 0, _ => []
  | fuel + 1, t => match t.kids with
    | [.node _ [extended, .node _ kids], more] =>
      let extended := extendedOf fuel extended
      let one := match kids with
        | [word, type, name, last] => match isWord last t%";" && isWord word t%"required" with
          | true => ⟨name.identifier, typeOf fuel [] type, true, none, extended⟩
          | false => ⟨type.identifier, typeOf fuel [] word, false, defaultOf name, extended⟩
        | _ => ⟨[], default, false, none, extended⟩
      one :: dictionaryMembersOf fuel more
    | _ => []

/-- The strings of an |EnumValueList|. -/
def enumerationValues (t : Tree) : List Text :=
  (t.tokens.filter fun one => !one.classes.isEmpty).map fun one => unquoted one.text

/-- `: B`. -/
def inheritanceOf (t : Tree) : Option Text :=
  match t.kids with
  | [_, name] => some name.identifier
  | _ => none

/-- A |Definition|. -/
def definitionOf : (fuel : Nat) → (extended : List Extended) → (isPartial : Bool) → (isCallback : Bool) → Tree → Option Definition
  | 0, _, _, _, _ => none
  | fuel + 1, extended, isPartial, isCallback, t => match t with
    | .token _ => none
    | .node alternative kids =>
      if Nat.beq alternative n%"Partial.1" then (kids[1]?).bind (definitionOf fuel extended true false)
      else if Nat.beq alternative n%"CallbackOrInterfaceOrMixin.1" then (kids[1]?).bind (definitionOf fuel extended false true)
      else if Nat.beq alternative n%"InterfaceRest.1" then match kids with
        | [name, inherits, _, members, _, _] =>
          some (.holder ⟨.interface, false, name.identifier, inheritanceOf inherits, membersOf fuel members, extended, 0⟩)
        | _ => none
      else if Nat.beq alternative n%"PartialInterfaceRest.1" then match kids with
        | [name, _, members, _, _] => some (.holder ⟨.interface, true, name.identifier, none, membersOf fuel members, extended, 0⟩)
        | _ => none
      else if Nat.beq alternative n%"MixinRest.1" then match kids with
        | [_, name, _, members, _, _] => some (.holder ⟨.mixin, isPartial, name.identifier, none, membersOf fuel members, extended, 0⟩)
        | _ => none
      else if Nat.beq alternative n%"Namespace.1" then match kids with
        | [_, name, _, members, _, _] => some (.holder ⟨.namespace, isPartial, name.identifier, none, membersOf fuel members, extended, 0⟩)
        | _ => none
      else if Nat.beq alternative n%"CallbackRestOrInterface.2" then match kids with
        | [_, name, _, members, _, _] => some (.holder ⟨.callbackInterface, false, name.identifier, none, membersOf fuel members, extended, 0⟩)
        | _ => none
      else if Nat.beq alternative n%"CallbackRest.1" then match kids with
        | [name, _, type, _, arguments, _, _] =>
          some (.callbackFunction name.identifier (typeOf fuel [] type) (argumentsOf fuel arguments) extended)
        | _ => none
      else if Nat.beq alternative n%"Dictionary.1" then match kids with
        | [_, name, inherits, _, members, _, _] =>
          some (.dictionary ⟨false, name.identifier, inheritanceOf inherits, dictionaryMembersOf fuel members, extended⟩)
        | _ => none
      else if Nat.beq alternative n%"PartialDictionary.1" then match kids with
        | [_, name, _, members, _, _] => some (.dictionary ⟨true, name.identifier, none, dictionaryMembersOf fuel members, extended⟩)
        | _ => none
      else if Nat.beq alternative n%"Enum.1" then match kids with
        | [_, name, _, values, _, _] => some (.enumeration name.identifier (enumerationValues values) extended)
        | _ => none
      else if Nat.beq alternative n%"Typedef.1" then match kids with
        | [_, type, name, _] => some (.typedef name.identifier (typeOf fuel [] type) extended)
        | _ => none
      else if Nat.beq alternative n%"IncludesStatement.1" then match kids with
        | [interface, _, mixin, _] => some (.includes interface.identifier mixin.identifier extended)
        | _ => none
      else match kids.getLast? with
        | some only => definitionOf fuel extended isPartial isCallback only
        | none => none

/-- The definitions of a |Definitions|. One that is in none of the forms above is left out, and `definitions` says so. -/
def definitionsOf : (fuel : Nat) → Tree → List (Option Definition)
  | 0, _ => []
  | fuel + 1, t => match t.kids with
    | [extended, one, more] => definitionOf fuel (extendedOf fuel extended) false false one :: definitionsOf fuel more
    | _ => []

/-- Every one of a list, if each is there. -/
def every {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | some one :: more => (every more).map (one :: ·)
  | none :: _ => none

/-- The definitions of an IDL fragment, given its scalar values. -/
def definitions (text : Text) : Except Wrong (List Definition) :=
  match read n%"Definitions" text with
  | .error why => .error why
  | .ok tree => match every (definitionsOf (tree.size + 1) tree) with
    | some all => .ok all
    | none => .error .undecided

end Web.Idl
