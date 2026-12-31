import Crypto.Asn1.Scope

/-!
# Types where they are written

What a type is once its names are looked up, its tags are put on and its components are in place: `form` (X.680, 17 to 37, 44 to 48). With
it come what it needs: numbers (X.680, 19), classes (X.681, 9), objects (X.681, 11), sets of them (X.681, 12) and what is taken from their
fields (X.681, 14 and 15).

A type can be in itself (X.680, 3.8.61), so a component keeps its type as it is written, with the place where that is. All functions
here go down with `fuel`, and one that has none left has gone in a circle.

A comment names a sentence of the texts by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Asn1

abbrev Result := Except Fault

def circle {α : Type} : Result α := .error ⟨"3.8.61", "something is defined by itself alone"⟩

/-- A tag of the universal class. -/
def universal (number : Nat) : Tag := ⟨.universal, number⟩

/-- A component of a type, or an alternative, with the place where its type is written. -/
structure Component where
  name : String
  scope : Scope
  type : Ty
  presence : Presence := .required
  /-- The number that automatic tagging gives it (X.680, 25.8 and 25.10; 29.5). -/
  automatic : Option Nat := none
  /-- Constraints that it has from the type around it, each with its place: a table on INSTANCE OF is one on both of its components (X.682, A.2
  and A.3). -/
  constraints : List (Scope × Constraint) := []
deriving Inhabited

/-- What was added to a type at one time: a component, or a group of them with its version (X.680, 3.8.31 and 3.8.32). -/
inductive Addition where
  | one (own : Component)
  | group (version : Option Nat) (all : List Component)
deriving Inhabited

def Addition.components : Addition → List Component
  | .one own => [own]
  | .group _ all => all

/-- The components of a type: those of its root before and behind the place where more can come, and the ones that came (X.680, 3.8.35 and
3.8.39). `more` is none when no more can come. -/
structure Members where
  first : List Component
  more : Option (List Addition) := none
  last : List Component := []
deriving Inhabited

/-- The root of a type (X.680, 3.8.39). -/
def Members.root (own : Members) : List Component := own.first ++ own.last

def Members.added (own : Members) : List Component := (own.more.getD []).flatMap Addition.components

/-- All in the order in which they are written (X.680, 25.6.3). -/
def Members.all (own : Members) : List Component := own.first ++ own.added ++ own.last

/-- What a type is without its tags and constraints. -/
inductive Kind where
  | boolean
  /-- With the names that some numbers have in its notation (X.680, 19.3). -/
  | integer (named : List (String × Int))
  /-- Its values by their numbers, those of the root and those that were added (X.680, 20.2 to 20.6). -/
  | enumerated (root : List (String × Int)) (more : Option (List (String × Int)))
  | real
  /-- With the names that some bits have (X.680, 22.4). -/
  | bitString (named : List (String × Int))
  | octetString
  | null
  | sequence (own : Members)
  | set (own : Members)
  | sequenceOf (name : Option String) (scope : Scope) (of : Ty)
  | setOf (name : Option String) (scope : Scope) (of : Ty)
  | choice (own : Members)
  | objectIdentifier | relativeOid | iri | relativeIri
  /-- These three have the values of a sequence that the texts give (X.680, 36.4, 37.4 and 44.4). -/
  | embeddedPdv | external | characterString
  | time
  | date | timeOfDay | dateTime | duration
  | string (name : String)
  /-- GeneralizedTime, UTCTime or ObjectDescriptor (X.680, 45.1). -/
  | useful (name : String)
  /-- Any type at all: a field of a class whose type the object says (X.681, 14.2 and 14.4). -/
  | open_
deriving Inhabited

/-- A class where it is written, with what makes it another one than all others: the place of its definition. Two that are written the same are
two (X.681, 8.2, sentence 4). -/
structure Class where
  key : String
  scope : Scope
  own : ClassDefinition
deriving Inhabited

def Class.field? (own : Class) (name : String) : Option ClassField :=
  own.own.fields.find? (·.name == name)

/-- A type where it is written. -/
structure Form where
  kind : Kind
  /-- Its tags, the outermost first, without those that are replaced (X.680, 31.2.6). A choice and an open type have none of their own (X.680,
  29.8; X.681, 14.2 b). -/
  tags : List Tag
  /-- The constraints on it, each with its place, in the order in which they are applied (X.680, 3.8.69). -/
  constraints : List (Scope × Constraint) := []
  /-- The name under which it is written, for the tags of XML (X.680, 26.10). -/
  reference : Option String := none
  /-- The production of the built-in type that it is, for Tables 4 and 5 (X.680, 12.36.2 and 26.5). -/
  builtin : String
  /-- The instructions for encodings that it has, each with its encoding reference, the outermost first (X.680, 9.1, 9.5 and 9.7). They change no
  value (X.680, 31.1.4), and X.690 has none (X.690, 8.1.1.5). -/
  instructions : List (String × Written) := []
  /-- What is written for it behind all names, tags and constraints, and where: for its normal form (X.680, C.3). -/
  base : Scope × Ty := default
  /-- The field of a class as which it is written, if it is one (X.681, 14.1). -/
  field : Scope × Ty := default
  /-- That class, where no name in `field` says it: for what objects have (X.681, 15.7 and 15.8). -/
  class_ : Option Class := none
  /-- How many of its constraints are those of the type of the field of a class that it is, which are no constraints on the field (X.680, 51.1, Table 11). -/
  inherited : Nat := 0
deriving Inhabited

/-- The field of a class that a type is, for a table on it (X.682, 10.1 and 10.2). -/
def Form.field? (own : Form) : Option (Scope × Ref × List String) :=
  match own.field with
  | (scope, .field of _ path) => some (scope, of, path)
  | _ => none

/-- With one tag more (X.680, 31.2.4): beside the others if it is explicit, and in place of the outermost one if not (X.680, 31.2.6). -/
def Form.tag (own : Form) (tag : Tag) (isExplicit : Bool) : Form :=
  { own with tags := tag :: if isExplicit then own.tags else own.tags.tail }

/-! ## Without a look at names -/

/-- Whether a type is tagged where it stands: with a tag before it, behind any instructions for encodings (X.680, 25.2). `encoding` is what a
prefix without a name is about (X.680, 31.3.3). -/
def Ty.isTagged (encoding : String) : Ty → Bool
  | .tagged isNamed tagClass _ how of => isNamed || tagClass.isSome || how.isSome || encoding == "TAG" || of.isTagged encoding
  | .instructed _ _ of | .constrained of _ => of.isTagged encoding
  | _ => false

/-- The components among those that are written, with their groups. -/
def partsOf : List Part → List (String × Ty × Presence)
  | [] => []
  | .one name type presence :: more => (name, type, presence) :: partsOf more
  | .group _ parts :: more => (parts.filterMap fun
      | .one name type presence => some (name, type, presence)
      | _ => none) ++ partsOf more
  | .componentsOf _ :: more => partsOf more

/-- Whether automatic tagging is for these: the module asks for it (X.680, 13.3), and none of them has a tag where it stands (X.680, 25.3 and
29.2). That is looked at before `COMPONENTS OF` is put in its place, so that a tag in there does not count (X.680, 25.4). -/
def isAutomatic (scope : Scope) : Lists → Bool
  | .mk first more last _ => scope.module.tags == .automatic &&
      (partsOf (first ++ more.getD [] ++ last.getD [])).all fun (_, type, _) => !type.isTagged scope.module.encoding

/-- The numbers of an enumeration (X.680, 20.3 to 20.6). Those with a number have it. The others of the root get the numbers from 0 on that
none of the root has, in their order. Behind the marker each gets the smallest number that is in none of the root and is larger than all of
those added before it. `numbered` are what was written, with the numbers looked up. -/
def enumerate (root more : List (String × Option Int)) : List (String × Int) × List (String × Int) :=
  let given := root.filterMap (·.2)
  let rec inRoot : (fuel next : Nat) → List (String × Option Int) → List (String × Int)
    | 0, _, _ => []
    | _, _, [] => []
    | fuel + 1, next, (name, some n) :: rest => (name, n) :: inRoot fuel next rest
    | fuel + 1, next, (name, none) :: rest =>
      if given.contains (next : Int) then inRoot fuel (next + 1) ((name, none) :: rest)
      else (name, (next : Int)) :: inRoot fuel (next + 1) rest
  let own := inRoot (2 * root.length + 1) 0 root
  let taken := own.map (·.2)
  let rec behind : (fuel : Nat) → (next : Int) → List (String × Option Int) → List (String × Int)
    | 0, _, _ => []
    | _, _, [] => []
    | fuel + 1, next, (name, some n) :: rest => (name, n) :: behind fuel (max next (n + 1)) rest
    | fuel + 1, next, (name, none) :: rest =>
      if taken.contains next then behind fuel (next + 1) ((name, none) :: rest)
      else (name, next) :: behind fuel (next + 1) rest
  (own, behind (root.length + 2 * more.length + 1) 0 more)

/-! ## Classes and objects -/

/-- What a field of an object has (X.681, 11.7). -/
inductive Setting where
  | type (scope : Scope) (own : Ty)
  | written (scope : Scope) (own : Written)
deriving Inhabited

/-- An object: what its fields have (X.681, 3.4.9). `key` says which one it is. -/
structure Object where
  key : String
  /-- Where it is written, for one that has no name: two of these are two objects, also when they are written alike. -/
  place : String := ""
  of : Class
  settings : List (String × Setting)
deriving Inhabited

/-- A set of objects; `more` is what is behind its extension marker, if it has one (X.681, 3.4.4 and 3.4.12). -/
structure Objects where
  root : List Object
  more : Option (List Object) := none
  /-- The class that the name of the set says, for a set without an object (X.681, 15.9). -/
  of : Option Class := none
  /-- One object by its name, for Table 1 (X.681, 15.5). -/
  isOne : Bool := false
  /-- Something is written before its marker, and gives no object, which only the marker alone may do (X.681, 12.3, sentence 5). -/
  isNothing : Bool := false
  /-- It is what objects have in a field, which can be nothing (X.681, 15.12, sentences 1 and 2). -/
  isTaken : Bool := false
deriving Inhabited

def Objects.all (own : Objects) : List Object := own.root ++ own.more.getD []

/-- Whether these are one object. -/
def Object.isOne (a b : Object) : Bool :=
  a.key == b.key && a.place == b.place

/-- The same object where it is written, if it has no name. -/
def Object.at_ (own : Object) (place : String) : Object :=
  if own.place.isEmpty && own.key.startsWith "{" then { own with place } else own

/-- Without those that are there already. -/
def Objects.distinct (all : List Object) : List Object :=
  all.foldl (fun own one => if own.any one.isOne then own else own ++ [one]) []

/-- The setting that a class gives a field which an object leaves out (X.681, 9.5, sentence 7; 9.6, sentence 6; 9.9 to 9.12). -/
def Class.default? (own : Class) (name : String) : Option Setting :=
  match own.field? name with
  | some (.type _ (.default type)) => some (.type own.scope type)
  | some (.value _ _ _ (.default value)) | some (.variableValue _ _ (.default value)) | some (.valueSet _ _ (.default value))
  | some (.variableValueSet _ _ (.default value)) | some (.object _ _ (.default value)) | some (.objectSet _ _ (.default value)) =>
    some (.written own.scope value)
  | _ => none

def Object.setting? (own : Object) (name : String) : Option Setting :=
  (own.settings.lookup name).or (own.of.default? name)

/-- The production by which a field's setting is written (X.681, 11.7): a type, a value, a set of values, an object or a set of objects. -/
def ClassField.production : ClassField → String
  | .type .. => "Type"
  | .value .. | .variableValue .. => "Value"
  | .valueSet .. | .variableValueSet .. => "ValueSet"
  | .object .. => "Object"
  | .objectSet .. => "ObjectSet"

/-- What Table 1 calls a field (X.681, 15.5). -/
def ClassField.said : ClassField → String
  | .type .. => "type field"
  | .value .. => "fixed-type value field"
  | .variableValue .. => "variable-type value field"
  | .valueSet .. => "fixed-type value set field"
  | .variableValueSet .. => "variable-type value set field"
  | .object .. => "object field"
  | .objectSet .. => "object set field"

/-- The notation that a field of one object or of a set of them is, by Table 1 (X.681, 15.5 and 15.11). -/
def caseOfField? (isOne : Bool) (field : ClassField) : Option String :=
  (Gen.fromObjects.find? fun (first, second, _) => first == (if isOne then "object" else "object set") && second == field.said).bind (·.2.2)

/-- Whether an object can be without a field. -/
def ClassField.isMandatory : ClassField → Bool
  | .type _ .required | .value _ _ _ .required | .variableValue _ _ .required | .valueSet _ _ .required | .variableValueSet _ _ .required
  | .object _ _ .required | .objectSet _ _ .required => true
  | _ => false

/-- All words of a syntax. -/
def wordsOf : List SyntaxToken → List String
  | [] => []
  | .literal own :: more => own :: wordsOf more
  | .field _ :: more => wordsOf more
  | .optional group :: more => wordsOf group ++ wordsOf more

/-- Whether a group begins with this word itself. -/
def beginsWithWord : List SyntaxToken → String → Bool
  | .literal own :: _, text => own == text
  | .optional group :: more, text => beginsWithWord group text || beginsWithWord more text
  | _, _ => false

/-- Whether an item can be the first one of what a syntax asks for next (X.681, 10.10). -/
def beginsWith (fields : List ClassField) (token : Token) : (fuel : Nat) → List SyntaxToken → Bool
  | 0, _ => false
  | _, [] => false
  | fuel + 1, .literal text :: _ => token.item == .name text || token.item == .sign text || fuel = 0
  | _ + 1, .field name :: _ => (fields.find? (·.name == name)).any fun field => table.canBegin field.production token
  | fuel + 1, .optional own :: more => beginsWith fields token fuel own || beginsWith fields token fuel more

/-- What the fields of an object have by the syntax of its class (X.681, 10.4 to 10.10 and 11.6): each word or comma as it is, for each field a
setting, as long as it can be, and an optional group when the next item can begin it, and only then. A group with a word that is there has a
setting, too (X.681, 10.12 d). `next` goes on with what is left. -/
def matchTokens (fields : List ClassField) (words : List String) : (fuel : Nat) → List SyntaxToken → Written →
    (next : List (String × Written) → Written → Option (List (String × Written))) → Option (List (String × Written))
  | 0, _, _, _ => none
  | _, [], own, next => next [] own
  | fuel + 1, .literal text :: more, own, next => match own with
    | token :: rest => if token.item == .name text || token.item == .sign text then matchTokens fields words fuel more rest next else none
    | [] => none
  | fuel + 1, .optional group :: more, own, next =>
    -- A word of the syntax is no setting, so a group that would begin with it as one is not there (X.681, 10.6, sentence 4).
    let isWord := own.head?.any fun token => match token.item with
      | .name text => words.contains text && !beginsWithWord group text
      | _ => false
    if !isWord && own.head?.any fun token => beginsWith fields token 32 group then
      matchTokens fields words fuel group own fun got rest =>
        if got.isEmpty then none else matchTokens fields words fuel more rest fun others rest => next (got ++ others) rest
    else matchTokens fields words fuel more own next
  | fuel + 1, .field name :: more, own, next => do
    let field ← fields.find? (·.name == name)
    -- A setting takes no word of the syntax as its first item: the word wins (X.681, 10.6, sentence 4).
    if own.head?.any fun token => match token.item with
      | .name text => words.contains text
      | _ => false then none else
    (table.lengths field.production own).findSome? fun n =>
      if n = 0 then none else matchTokens fields words fuel more (own.drop n) fun others rest => next ((name, own.take n) :: others) rest

/-- All of what is written for an object. -/
def matchSyntax (fields : List ClassField) (fuel : Nat) (syntax_ : List SyntaxToken) (own : Written) : Option (List (String × Written)) :=
  matchTokens fields (wordsOf syntax_) fuel syntax_ own fun got rest => if rest.isEmpty then some got else none

/-- What stands between commas that no brackets are around. -/
def commas (own : Written) : List Written :=
  if own.isEmpty then [] else go own 0 []
where
  go : Written → (depth : Nat) → (now : Written) → List Written
    | [], _, now => [now.reverse]
    | token :: more, depth, now =>
      match token.item with
      | .sign "{" | .sign "(" | .sign "[" | .sign "[[" => go more (depth + 1) (token :: now)
      | .sign "}" | .sign ")" | .sign "]" | .sign "]]" => go more (depth - 1) (token :: now)
      | .sign "," => if depth = 0 then now.reverse :: go more 0 [] else go more depth (token :: now)
      | _ => go more depth (token :: now)

/-- The settings of an object whose class has no syntax: the name of a field and its setting, in any order (X.681, 11.5). -/
def defaultSettings (own : Written) : List (String × Written) :=
  (commas own).filterMap fun
    | token :: more => match token.item with
      | .field name => some (name, more)
      | _ => none
    | [] => none

/-- A name with a path of fields behind it: what it begins with, its arguments, and the names of the fields (X.681, 15.1). -/
def splitFields (own : Written) : Written × List String :=
  match own.findIdx? fun token => match token.item with
    | .field _ => true
    | _ => false with
  | none => (own, [])
  | some i => ((own.take i).dropLast, (own.drop i).filterMap fun token => match token.item with
      | .field name => some name
      | _ => none)

/-- A reference with its arguments, from its items (X.683, 9.2 and 9.5). -/
def referenceOf (own : Written) : Ref × Option (List Written) :=
  let i := (own.findIdx? (·.item == .sign "{")).getD own.length
  let name := own.take i
  let ref : Ref := match name with
    | module :: _ :: name :: _ => ⟨some module.text, withHyphens name.text.toList⟩
    | name :: _ => ⟨none, withHyphens name.text.toList⟩
    | [] => ⟨none, ""⟩
  (ref, if i < own.length then some (commas (((own.drop i).drop 1).dropLast)) else none)

/-- Whether an item is a reference that begins with a small letter: of a value or an object. -/
def isLow (own : Written) : Bool :=
  match own.reverse.find? fun token => match token.item with
    | .name _ => true
    | _ => false with
  | some token => isIdentifier token.text
  | none => false

/-- The two classes that are there without an import (X.681, 8.4, A.3 and B.3), as the texts write them. -/
def usefulClasses : List (String × ClassDefinition) :=
  [Gen.typeIdentifier, Gen.abstractSyntax].filterMap fun text =>
    -- Their names are reserved words, so that no module can assign them (X.680, 12.38): what is read is what stands behind `::=`.
    match scan text with
    | .ok (name :: _ :: tokens, _) => match readClass (splitBrackets none tokens) with
      | some (.definition own) => some (name.text, own)
      | _ => none
    | _ => none

/-- A module with explicit tags or automatic ones, for the types that the texts write themselves (X.680, 36.5, 37.5 and 44.5; X.681, C.6). -/
def ownModule (tags : TagDefault) : Module := { name := "", tags }

/-- What stands for a parameter of an abstract syntax that nobody has given yet (X.683, 10.1 and 10.2). -/
def openParameter : Written := [⟨"", "", .sign ""⟩]

/-- Whether something that is written needs a parameter of the abstract syntax, in it or in what its own parameters are given (X.683, 10.3). -/
def isOpen : (fuel : Nat) → Scope → Written → Bool
  | 0, _, _ => false
  | fuel + 1, scope, own => own == openParameter || own.any fun token => match token.item with
    | .name name => match scope.actual.find? (·.1 == name) with
      | some (_, place, written, _) => isOpen fuel place written
      | none => false
    | _ => false

/-- A type that a text writes, in a module with automatic tags. -/
def associated (text : String) : Option Ty := do
  let .ok (tokens, _) := scan text | none
  readType tokens

mutual
/-- A whole number: digits, with a sign or without, a name that its type gives it, before any value of the module of the same name (X.680, 19.9,
19.11 and 19.12), a reference to a value of the integers (X.680, 19.4, 22.3, 31.2.3 and 32.4), or what an object has. -/
def intOf (spec : Spec) (fuel : Nat) (scope : Scope) (named : List (String × Int)) (own : Written) : Result Int := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    match own with
    | [token] => match token.item with
      | .number text => return ((decimal? text).getD 0 : Nat)
      | .name text => match named.lookup text with
        | some n => return n
        | none => intOfReference spec fuel scope own
      | _ => throw ⟨"19.9", "this is no whole number"⟩
    | [sign, number] =>
      if sign.item == .sign "-" then
        let n ← intOf spec fuel scope [] [number]
        -- A minus before a zero is no notation (X.680, 19.2).
        if n = 0 then throw ⟨"19.2", "a minus stands before a zero"⟩ else return -n
      else throw ⟨"19.9", "this is no whole number"⟩
    | _ => intOfReference spec fuel scope own

def intOfReference (spec : Spec) (fuel : Nat) (scope : Scope) (own : Written) : Result Int := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    match splitFields own with
    | (own, []) =>
      let (name, arguments) := referenceOf own
      match spec.find? scope name with
      | some (.parameter place written governor) =>
        -- The names of numbers are those of its governor (X.683, 8.4 and 9.7).
        let named := match governor.bind readType with
          | some type => match form spec fuel scope type with
            | .ok inner => match inner.kind with
              | .integer named => named
              | _ => []
            | .error _ => []
          | none => []
        intOf spec fuel place named written
      | some (.assigned module found) =>
        let some inside := bind? scope module found arguments | throw ⟨"X.683, 9.6", s!"`{name.name}` has other parameters"⟩
        match found.meaning with
        | .value type written =>
          match (← form spec fuel inside type).kind with
          | .integer named => intOf spec fuel inside named written
          | _ => throw ⟨"19.4", s!"`{name.name}` is no whole number"⟩
        | _ => throw ⟨"19.4", s!"`{name.name}` is no value"⟩
      | none => throw (spec.unknown scope name)
    | (own, path) => match ← settingOf spec fuel scope own path with
      | .written place written => intOf spec fuel place [] written
      | .type .. => throw ⟨"X.681, 15.5", "this is a type"⟩

/-- A class where it is written (X.681, 9.2). -/
def classFor (spec : Spec) (fuel : Nat) (scope : Scope) (key : String) (own : ClassNotation) : Result Class := do
  match fuel with
  | 0 => circle
  | fuel + 1 => match own with
    -- A field with a parameter behind its name is one of a type or of a class by what that is given (X.683, 8.3, sentence 10).
    | .definition own => return ⟨key, scope, if scope.actual.isEmpty then own else { own with fields := own.fields.map fun field => match field with
        | .object name link given => if spec.isClassHere? 64 scope link == some false then .value name (.defined link none) false given else field
        | .objectSet name link given => if spec.isClassHere? 64 scope link == some false then .valueSet name (.defined link none) given else field
        | field => field }⟩
    | .defined name arguments => classNamed spec fuel scope name arguments

/-- The class that a reference names (X.681, 8.3 and 8.4). One name for another is the same class (X.681, 8.2). A name of capital letters can
be written as if it were a type, and is a class when it is one (X.683, 8.5). -/
def classNamed (spec : Spec) (fuel : Nat) (scope : Scope) (name : Ref) (arguments : Option (List Written)) : Result Class := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    if let some own := usefulClasses.lookup name.name then return ⟨name.name, .mk (ownModule .explicit) [], own⟩
    match spec.find? scope name with
    | some (.parameter place written _) =>
      let some own := readClass written | throw ⟨"X.683, 9.6", s!"what `{name.name}` is given is no class"⟩
      classFor spec fuel place name.name own
    | some (.assigned module found) =>
      let some inside := bind? scope module found arguments | throw ⟨"X.683, 9.6", s!"`{name.name}` has other parameters"⟩
      let key := s!"{module.name}.{found.name}" ++ argumentsHere spec scope arguments
      match found.meaning with
      | .class own => classFor spec fuel inside key own
      | .type (.defined other arguments) => classNamed spec fuel inside other arguments
      | _ => throw ⟨"X.681, 8.3", s!"`{name.name}` is no class"⟩
    | none => throw (spec.unknown scope name "X.681, 8.3")

/-- The class of a field that is a link, or the field itself, at the end of a path (X.681, 9.13 and 9.14). -/
def fieldAt (spec : Spec) (fuel : Nat) (of : Class) (path : List String) : Result (Class × ClassField) := do
  match fuel with
  | 0 => circle
  | fuel + 1 => match path with
    | [] => throw ⟨"X.681, 9.14", "there is no field"⟩
    | name :: more =>
      let some field := of.field? name | throw ⟨"X.681, 9.13", s!"`&{name}` is no field of `{of.key}`"⟩
      if more.isEmpty then return (of, field)
      else match field with
        | .object _ link _ | .objectSet _ link _ => fieldAt spec fuel (← classNamed spec fuel of.scope link none) more
        | _ => throw ⟨"X.681, 9.14", s!"`&{name}` is no link"⟩

/-- An object of a class where it is written: a definition by the syntax of its class or without one, a reference, or one that another object
has (X.681, 11.3 to 11.6). -/
def objectOf (spec : Spec) (fuel : Nat) (scope : Scope) (of : Class) (key : String) (own : Written) : Result Object := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    if own.head?.any (·.item == .sign "{") then
      let body := inside own
      let settings ← match of.own.syntax_ with
        | none =>
          let settings := defaultSettings body
          -- Each part is a field with its setting (X.681, 11.4, sentence 3, and 11.5).
          if settings.length != (commas body).length then throw ⟨"X.681, 11.5", "a part is no field with a setting"⟩
          pure settings
        | some syntax_ => match matchSyntax of.own.fields (body.length + 256) syntax_ body with
          | some own => pure own
          | none => throw ⟨"X.681, 11.6", s!"this is not the syntax of `{of.key}`"⟩
      -- A field that can be left out is left out when it gets what another object does not have (X.681, 15.13).
      let settings ← settings.filterM fun (name, written) => do
        let (from_, path) := splitFields written
        if path.isEmpty || from_.isEmpty || (of.field? name).all ClassField.isMandatory then return true
        match settingOf spec fuel scope from_ path with
        | .error why => return why.rule != "X.681, 15.13"
        | .ok _ => return true
      let settings ← settings.mapM fun (name, written) => do
        match of.field? name with
        | none => throw ⟨"X.681, 11.5", s!"`&{name}` is no field of `{of.key}`"⟩
        | some (.type ..) => match readType written with
          | some type => return (name, Setting.type scope type)
          | none => throw ⟨"X.681, 11.7", s!"what `&{name}` has is no type"⟩
        | some field =>
          -- (X.681, 11.7)
          if !(table.lengths field.production written).contains written.length then
            throw ⟨"X.681, 11.7", s!"what `&{name}` has is no {field.production}"⟩
          return (name, Setting.written scope written)
      -- Every field has a setting that can't be without one, and none has two (X.681, 10.11 and 11.5).
      if let some field := of.own.fields.find? fun field => field.isMandatory && (settings.lookup field.name).isNone then
        throw ⟨"X.681, 11.5", s!"`&{field.name}` has nothing"⟩
      if !(twice (settings.map (·.1))).isEmpty then throw ⟨"X.681, 11.5", "a field stands there twice"⟩
      return { key := if key.isEmpty then " ".intercalate (namesHere spec 64 scope own) else key, of, settings }
    else match splitFields own with
      | (own, []) =>
        let (name, arguments) := referenceOf own
        match spec.find? scope name with
        | some (.parameter place written _) => objectOf spec fuel place of "" written
        | some (.assigned module found) =>
          let some inside := bind? scope module found arguments | throw ⟨"X.683, 9.6", s!"`{name.name}` has other parameters"⟩
          let (link, written) ← match found.meaning with
            | .object link written => pure (link, written)
            | .value (.defined link none) written => pure (link, written)
            | _ => throw ⟨"X.681, 8.3", s!"`{name.name}` is no object"⟩
          let own ← classNamed spec fuel inside link none
          if own.key != of.key then throw ⟨"X.681, 8.2", s!"`{name.name}` isn't of the class that is asked for"⟩
          objectOf spec fuel inside of (s!"{module.name}.{found.name}" ++ argumentsHere spec scope arguments) written
        | none => throw (spec.unknown scope name "X.681, 8.3")
      | (own, path) =>
        -- The field is one for objects of the same class (X.681, 8.2 and 11.3).
        let from_ ← linked spec fuel (← objectsNamed spec fuel scope own) path.dropLast
        ofClass spec fuel from_ (path.getLast?.getD "") of
        match ← settingOf spec fuel scope own path with
        | .written place written => objectOf spec fuel place of "" written
        | .type .. => throw ⟨"X.681, 15.5", "this is a type"⟩

/-- What a field has at the end of a path that begins at an object (X.681, 15.2 and 15.4). -/
def settingOf (spec : Spec) (fuel : Nat) (scope : Scope) (own : Written) (path : List String) : Result Setting := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let (name, arguments) := referenceOf own
    let (place, link, written) ← match spec.find? scope name with
      | some (.assigned module found) =>
        let some inside := bind? scope module found arguments | throw ⟨"X.683, 9.6", s!"`{name.name}` has other parameters"⟩
        match found.meaning with
        | .object link _ | .value (.defined link none) _ => pure (inside, link, own)
        | _ => throw ⟨"X.681, 15.4", s!"`{name.name}` is no object"⟩
      -- A dummy reference stands for an object of the class that governs it (X.683, 8.3, sentence 12).
      | some (.parameter place written governor) => match governor with
        | some governor =>
          let (link, arguments) := referenceOf governor
          return ← settingAt spec fuel (← objectOf spec fuel place (← classNamed spec fuel scope link arguments) "" written) path
        | none => return ← settingOf spec fuel place written path
      | none => throw (spec.unknown scope name "X.681, 8.3")
    let of ← classNamed spec fuel place link none
    settingAt spec fuel (← objectOf spec fuel scope of "" written) path

def settingAt (spec : Spec) (fuel : Nat) (own : Object) (path : List String) : Result Setting := do
  match fuel with
  | 0 => circle
  | fuel + 1 => match path with
    | [] => throw ⟨"X.681, 9.14", "there is no field"⟩
    | name :: more =>
      let some setting := own.setting? name | throw ⟨"X.681, 15.13", s!"`&{name}` has nothing"⟩
      if more.isEmpty then return setting
      else match own.of.field? name, setting with
        | some (.object _ link _), .written place written =>
          settingAt spec fuel (← objectOf spec fuel place (← classNamed spec fuel own.of.scope link none) "" written) more
        | _, _ => throw ⟨"X.681, 15.4", s!"`&{name}` is no object"⟩

/-- A set of objects where it is written: between braces, a reference, or what objects have (X.681, 12.3 and 12.10). -/
def objectsOf (spec : Spec) (fuel : Nat) (scope : Scope) (of : Class) (own : Written) (site : String := "") : Result Objects := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    if own.head?.any (·.item == .sign "{") then
      let .ok tree := table.parse "ObjectSet" own | throw ⟨"X.681, 12.3", "this is no set of objects"⟩
      let some spec_ := tree.part? "ObjectSetSpec" | throw ⟨"X.681, 12.3", "this is no set of objects"⟩
      let part (name : String) : Result Objects := match spec_.part? name with
        | none => pure { root := [] }
        | some tree => match elementsOf tree.fuel tree with
          | some elements => objectsIn spec fuel scope of elements s!"{site}/{name.take 1}"
          | none => throw ⟨"X.681, 12.10", "these are no objects"⟩
      let root ← part "RootElementSetSpec"
      let more ← part "AdditionalElementSetSpec"
      let isNothing := (spec_.part? "RootElementSetSpec").isSome && root.all.isEmpty && root.more.isNone && more.all.isEmpty && !root.isTaken
      let isMarked := spec_.parts.any fun part => part.tokens.any (·.item == .sign "...") && part.name == ""
      -- What a set behind the marker or before it can get counts for this one, too (X.681, 12.5). One that is in the root stays there.
      if isMarked then
        let added := Objects.distinct ((root.more.getD []) ++ more.all)
        return { root := root.root, more := some (added.filter fun one => !root.root.any one.isOne), isNothing }
      else return { root with isNothing }
    else
      let (name, path) := splitFields own
      let (reference, arguments) := referenceOf name
      if path.isEmpty then
        match spec.find? scope reference with
        | some (.parameter place written _) => objectsOf spec fuel place of written site
        | some (.assigned module found) =>
          let some inside := bind? scope module found arguments | throw ⟨"X.683, 9.6", s!"`{reference.name}` has other parameters"⟩
          let (link, written) ← match found.meaning with
            | .objectSet link written => pure (link, written)
            | .valueSet (.defined link none) _ _ => pure (link, (found.written.dropWhile (·.item != .sign "::=")).drop 1)
            | _ => throw ⟨"X.681, 8.3", s!"`{reference.name}` is no set of objects"⟩
          let own ← classNamed spec fuel inside link none
          if own.key != of.key then throw ⟨"X.681, 8.2", s!"`{reference.name}` isn't of the class that is asked for"⟩
          objectsOf spec fuel inside of written (s!"{module.name}.{reference.name}" ++ argumentsHere spec scope arguments)
        | none => throw (spec.unknown scope reference "X.681, 8.3")
      else
        -- What all objects of a set have in a field together (X.681, 15.10 and 15.12), also through links before it (X.681, 15.2 and 15.4).
        let from_ ← linked spec fuel (← objectsNamed spec fuel scope name) path.dropLast
        let last := path.getLast?.getD ""
        ofClass spec fuel from_ last of
        let found ← from_.all.filterMapM (objectsAt spec fuel · last)
        -- When all cells are empty the set has nothing and gets nothing (X.681, 15.12, sentence 1).
        let isEmpty := !from_.all.isEmpty && found.isEmpty
        return { root := Objects.distinct (found.flatMap (·.root)), isTaken := true
                 more := if !isEmpty && (found.any (·.more.isSome) || from_.more.isSome) then some (Objects.distinct (found.flatMap (·.more.getD []))) else none }

/-- The objects that an object has in a link field, one or a set; none where the cell is empty (X.681, 13.4 and 15.2). -/
def objectsAt (spec : Spec) (fuel : Nat) (own : Object) (name : String) : Result (Option Objects) := do
  match fuel with
  | 0 => circle
  | fuel + 1 => match own.of.field? name, own.setting? name with
    | some (.object _ link _), some (.written place written) =>
      return some { root := [(← objectOf spec fuel place (← classNamed spec fuel own.of.scope link none) "" written).at_ s!"{own.key}{own.place}&{name}"], isOne := true }
    | some (.objectSet _ link _), some (.written place written) =>
      return some (← objectsOf spec fuel place (← classNamed spec fuel own.of.scope link none) written s!"{own.key}{own.place}&{name}")
    | some (.object ..), none | some (.objectSet ..), none => return none
    | none, _ => throw ⟨"X.681, 9.13", s!"`&{name}` is no field of `{own.of.key}`"⟩
    | _, _ => throw ⟨"X.681, 9.14", s!"`&{name}` is no link"⟩

/-- What a path of links leads to from some objects: the first part of what is taken from objects (X.681, 15.4). -/
def linked (spec : Spec) (fuel : Nat) (own : Objects) (path : List String) : Result Objects := do
  match fuel with
  | 0 => circle
  | fuel + 1 => match path with
    | [] => return own
    | name :: more =>
      let found ← own.all.filterMapM (objectsAt spec fuel · name)
      -- The class of what is there, which the path says when no object is there yet.
      let of : Option Class ← match (own.all.head?.map (·.of)).or own.of with
        | some of => match of.field? name with
          | some (.object _ link _) | some (.objectSet _ link _) => some <$> classNamed spec fuel of.scope link none
          | some _ => throw ⟨"X.681, 9.14", s!"`&{name}` is no link"⟩
          | none => throw ⟨"X.681, 9.13", s!"`&{name}` is no field of `{of.key}`"⟩
        | none => pure none
      linked spec fuel { root := Objects.distinct (found.flatMap (·.root)), of, isOne := own.isOne && found.all (·.isOne)
                         more := if found.any (·.more.isSome) || own.more.isSome then some (Objects.distinct (found.flatMap (·.more.getD []))) else none } more

/-- That a field of some objects is a link to objects of a class (X.681, 8.2, 11.3 and 12.10). -/
def ofClass (spec : Spec) (fuel : Nat) (own : Objects) (name : String) (of : Class) : Result Unit := do
  match fuel with
  | 0 => circle
  | fuel + 1 => match (own.all.head?.map (·.of)).or own.of with
    | none => return ()
    | some from_ => match from_.field? name with
      | some (.object _ link _) | some (.objectSet _ link _) =>
        if (← classNamed spec fuel from_.scope link none).key != of.key then throw ⟨"X.681, 8.2", s!"`&{name}` has objects that aren't of the class asked for"⟩
      | some _ => throw ⟨"X.681, 15.5", s!"`&{name}` has no objects"⟩
      | none => throw ⟨"X.681, 9.13", s!"`&{name}` is no field of `{from_.key}`"⟩

/-- The objects that a reference names, whatever their class is: one object or a set of them (X.681, 15.1). -/
def objectsNamed (spec : Spec) (fuel : Nat) (scope : Scope) (own : Written) : Result Objects := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let (name, arguments) := referenceOf own
    match spec.find? scope name with
    -- One object or a set of them, by how the dummy reference begins, of the class that governs it (X.683, 8.3, sentence 12).
    | some (.parameter place written governor) => match governor with
      | some governor =>
        let (link, arguments) := referenceOf governor
        let of ← classNamed spec fuel scope link arguments
        if isIdentifier name.name then return { root := [← objectOf spec fuel place of "" written], isOne := true }
        else return { (← objectsOf spec fuel place of written) with of := some of }
      | none => objectsNamed spec fuel place written
    | some (.assigned module found) =>
      let some inside := bind? scope module found arguments | throw ⟨"X.683, 9.6", s!"`{name.name}` has other parameters"⟩
      match found.meaning with
      | .object link _ | .value (.defined link none) _ =>
        return { root := [← objectOf spec fuel scope (← classNamed spec fuel inside link none) "" own], isOne := true }
      | .objectSet link _ | .valueSet (.defined link none) _ _ =>
        let of ← classNamed spec fuel inside link none
        return { (← objectsOf spec fuel scope of own) with of := some of }
      | _ => throw ⟨"X.681, 15.4", s!"`{name.name}` is no object"⟩
    | none => throw (spec.unknown scope name "X.681, 8.3")

/-- The arithmetic of sets of objects (X.680, 50.2 and 50.9; X.681, 12.10): all but some of all is not there for them (X.680, 50.3), and one
that can get more gives a result that can (X.680, 50.4). -/
def objectsIn (spec : Spec) (fuel : Nat) (scope : Scope) (of : Class) (own : Elements) (site : String := "") : Result Objects := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    -- One that is written here is the same as another one that is written alike, for these two (X.681, 12.10).
    let isIn (all : List Object) (one : Object) := all.any (·.key == one.key)
    match own with
    | .one written =>
      if written.head?.any (·.item == .sign "{") then return { root := [(← objectOf spec fuel scope of "" written).at_ site] }
      let (name, path) := splitFields written
      if path.isEmpty then
        if isLow (name.takeWhile (·.item != .sign "{")) then return { root := [← objectOf spec fuel scope of "" written] }
        else objectsOf spec fuel scope of written
      else if (path.getLast?.getD "").toList.head?.any Char.isLower && (objectOf spec fuel scope of "" written).isOk then
        return { root := [← objectOf spec fuel scope of "" written] }
      else objectsOf spec fuel scope of written
    | .union a b =>
      let a ← objectsIn spec fuel scope of a (site ++ "1")
      let b ← objectsIn spec fuel scope of b (site ++ "2")
      return { root := Objects.distinct (a.root ++ b.root)
               more := if a.more.isSome || b.more.isSome then some ((Objects.distinct (a.all ++ b.all)).filter fun one => !(a.root ++ b.root).any one.isOne)
                 else none }
    | .intersection a b =>
      let a ← objectsIn spec fuel scope of a
      let b ← objectsIn spec fuel scope of b
      let root := a.root.filter (isIn b.root)
      return { root, more := if a.more.isSome || b.more.isSome then some ((a.all.filter (isIn b.all)).filter fun one => !isIn root one) else none }
    | .except .all _ => throw ⟨"50.3", "ALL EXCEPT is not for objects"⟩
    | .except a b =>
      let a ← objectsIn spec fuel scope of a
      let b ← objectsIn spec fuel scope of b
      let root := a.root.filter fun one => !isIn b.root one
      return { root, more := a.more.map fun _ => (a.all.filter fun one => !isIn b.all one).filter fun one => !isIn root one }
    | _ => throw ⟨"50.6", "these are values and no objects"⟩

/-- What a type is (X.680, 17.2 and 17.3). -/
def form (spec : Spec) (fuel : Nat) (scope : Scope) (own : Ty) : Result Form := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let number (one : String × Written) : Result (String × Int) := do return (one.1, ← intOf spec fuel scope [] one.2)
    let plain (kind : Kind) (tag : Nat) (builtin : String) : Result Form := return { kind, tags := [universal tag], builtin, base := (scope, own) }
    match own with
    | .boolean => plain .boolean 1 "BooleanType"
    | .integer named =>
      let named ← named.mapM number
      -- Names and numbers are each there once (X.680, 19.5 and 19.6).
      if !(twice (named.map (·.1))).isEmpty then throw ⟨"19.6", "a name stands there twice"⟩
      if !(twice (named.map fun one => toString one.2)).isEmpty then throw ⟨"19.5", "a number stands there twice"⟩
      plain (.integer named) 2 "IntegerType"
    | .enumerated root more =>
      let read (own : List (String × Option Written)) : Result (List (String × Option Int)) := own.mapM fun (name, number) => do
        match number with
        | some written => return (name, some (← intOf spec fuel scope [] written))
        | none => return (name, none)
      let (first, behind) := enumerate (← read root) (← read (more.getD []))
      let all := first ++ behind
      if !(twice (all.map (·.1))).isEmpty then throw ⟨"20.2", "a name stands there twice"⟩
      if !(twice (all.map fun one => toString one.2)).isEmpty then throw ⟨"20.2", "a number stands there twice"⟩
      -- What was added goes up (X.680, 20.4).
      if !(behind.zip (behind.drop 1)).all fun (a, b) => a.2 < b.2 then throw ⟨"20.4", "a number is not larger than those added before it"⟩
      let isMarked := more.isSome || scope.module.isExtensible
      plain (.enumerated first (if isMarked then some behind else none)) 10 "EnumeratedType"
    | .real => plain .real 9 "RealType"
    | .bitString named =>
      let named ← named.mapM number
      if !(twice (named.map (·.1))).isEmpty then throw ⟨"22.5", "a name stands there twice"⟩
      if !(twice (named.map fun one => toString one.2)).isEmpty then throw ⟨"22.4", "a number stands there twice"⟩
      if named.any (·.2 < 0) then throw ⟨"22.3", "a bit has a number below zero"⟩
      plain (.bitString named) 3 "BitStringType"
    | .octetString => plain .octetString 4 "OctetStringType"
    | .null => plain .null 5 "NullType"
    | .sequence own => plain (.sequence (← members spec fuel scope 0 own)) 16 "SequenceType"
    | .set own => plain (.set (← members spec fuel scope 1 own)) 17 "SetType"
    | .choice alternatives => return { kind := .choice (← members spec fuel scope 2 alternatives), tags := [], builtin := "ChoiceType", base := (scope, own) }
    | .sequenceOf name of => plain (.sequenceOf name scope of) 16 "SequenceOfType"
    | .setOf name of => plain (.setOf name scope of) 17 "SetOfType"
    | .objectIdentifier => plain .objectIdentifier 6 "ObjectIdentifierType"
    | .relativeOid => plain .relativeOid 13 "RelativeOIDType"
    | .iri => plain .iri 35 "IRIType"
    | .relativeIri => plain .relativeIri 36 "RelativeIRIType"
    | .embeddedPdv => plain .embeddedPdv 11 "EmbeddedPDVType"
    | .external => plain .external 8 "ExternalType"
    | .time => plain .time 14 "TimeType"
    | .date => plain .date 31 "DateType"
    | .timeOfDay => plain .timeOfDay 32 "TimeOfDayType"
    | .dateTime => plain .dateTime 33 "DateTimeType"
    | .duration => plain .duration 34 "DurationType"
    | .characterString => plain .characterString 29 "UnrestrictedCharacterStringType"
    | .string name => match Gen.stringTypes.find? fun (one, other, _) => one == name || other == some name with
      | some (one, _, tag, _) => plain (.string one) tag "RestrictedCharacterStringType"
      | none => throw ⟨"41", s!"`{name}` is no type of strings"⟩
    | .useful name =>
      plain (.useful name) (if name == "GeneralizedTime" then 24 else if name == "UTCTime" then 23 else 7) "UsefulType"
    -- The type is that of the alternative, and constraints on the choice say nothing (X.680, 30.1, 30.2 and 30.4).
    | .selection name of => match (← form spec fuel scope of).kind with
      | .choice own => match own.all.find? (·.name == name) with
        | some one => componentForm spec fuel one
        | none => throw ⟨"30.1", s!"`{name}` is no alternative"⟩
      | _ => throw ⟨"30.1", "this is no choice"⟩
    | .tagged isNamed tagClass number how of =>
      -- Without `TAG:` a tag stands only where the module's prefixes are tags (X.680, 31.2.2); elsewhere what could be one is an instruction
      -- (X.680, 31.3.3).
      if !isNamed && scope.module.encoding != "TAG" then
        if tagClass.isNone && how.isNone then
          let inner ← form spec fuel scope of
          return { inner with instructions := (scope.module.encoding, number) :: inner.instructions }
        throw ⟨"31.2.2", "a tag needs `TAG:` here"⟩
      let n ← intOf spec fuel scope [] number
      if n < 0 then throw ⟨"31.2.3", "a tag has a number below zero"⟩
      let inner ← form spec fuel scope of
      let isDummy : Bool := match of with
        | .defined name none | .constrained (.defined name none) _ => name.module.isNone && scope.actual.any (·.1 == name.name)
        | _ => false
      let isBare := inner.tags.isEmpty || isDummy
      -- (X.680, 31.2.7 and 31.2.9)
      let isExplicit ← match how with
        | some .explicit => pure true
        | some .implicit => if isBare then throw ⟨"31.2.9", "what has no tag can't have an implicit one"⟩ else pure false
        | none => pure (isBare || scope.module.tags == .explicit)
      return inner.tag ⟨tagClass.getD .context, n.toNat⟩ isExplicit
    -- It is the same type (X.680, 31.1.4).
    | .instructed reference instruction of =>
      let inner ← form spec fuel scope of
      return { inner with instructions := (reference.getD scope.module.encoding, instruction) :: inner.instructions }
    | .constrained of by_ =>
      let inner ← form spec fuel scope of
      -- `INSTANCE OF C ({Set})` has the table on its identifier and, by that identifier, on its value (X.682, A.2 and A.3).
      match inner.builtin, inner.kind, by_ with
      | "InstanceOfType", .sequence members, .mk (.subtype (.one set) _) _ =>
        if set.head?.any (·.item == .sign "{") then
          let first := members.first.map fun one =>
            let more : Constraint := if one.name == "type-id" then by_ else .mk (.relation set [(some 0, ["type-id"])]) none
            { one with constraints := one.constraints ++ [(scope, more)] }
          return { inner with kind := .sequence { members with first } }
      | _, _, _ => pure ()
      return { inner with constraints := inner.constraints ++ [(scope, by_)] }
    | .any _ => return { kind := .open_, tags := [], builtin := "ObjectClassFieldType", base := (scope, own) }
    | .defined name arguments =>
      match spec.find? scope name with
      -- A set of values is its governor with that set as a constraint (X.680, 16.8; X.683, 8.3, sentence 11).
      | some (.parameter place written governor) => match governor.bind readType, readValueSet written with
        | some type, some (root, more) =>
          let inner ← form spec fuel scope type
          return { inner with constraints := inner.constraints ++ [(place, .mk (.subtype root more) none)] }
        | _, _ => match readType written with
          | some type => form spec fuel place type
          | none => throw ⟨"X.683, 9.6", s!"what `{name.name}` is given is no type"⟩
      | some (.assigned module found) =>
        let some inside := bind? scope module found arguments | throw ⟨"X.683, 9.6", s!"`{name.name}` has other parameters"⟩
        let inner ← match found.meaning with
          | .type own => form spec fuel inside own
          -- A set of values is its type with that set as a constraint (X.680, 16.6 and 16.8).
          | .valueSet type root more =>
            let inner ← form spec fuel inside type
            pure { inner with constraints := inner.constraints ++ [(inside, .mk (.subtype root more) none)] }
          | .class (.defined other arguments) => form spec fuel inside (.defined other arguments)
          | _ => throw ⟨"14.4", s!"`{name.name}` is no type"⟩
        return { inner with reference := some found.name }
      | none => throw (spec.unknown scope name)
    -- What a field of a class has, or of an object (X.681, 14.2 to 14.5 and 15.5).
    | .field of arguments path =>
      let asClass := classNamed spec fuel scope of arguments
      if let .error why := asClass then if why.isMissing then throw why
      if asClass.isOk then
        match ← fieldAt spec fuel (← classNamed spec fuel scope of arguments) path with
        | (found, .value _ type _ _) | (found, .valueSet _ type _) =>
          let inner ← form spec fuel found.scope type
          return { inner with builtin := "ObjectClassFieldType", field := (scope, own), inherited := inner.constraints.length }
        | (_, .object ..) | (_, .objectSet ..) => throw ⟨"X.681, 14.5", "an object is no type"⟩
        | _ => return { kind := .open_, tags := [], builtin := "ObjectClassFieldType", base := (scope, own), field := (scope, own) }
      else
        let first ← writtenOf of arguments
        let from_ ← linked spec fuel (← objectsNamed spec fuel scope first) path.dropLast
        let last := path.getLast?.getD ""
        -- A set can be empty as long as it can get objects (X.681, 15.9, sentence 1, and 15.12). When it has some, one has something there (X.681, 15.13).
        let some class_ := (from_.all.head?.map (·.of)).or (if from_.more.isSome then from_.of else none) |
          throw ⟨"X.681, 15.13", "there is no object"⟩
        if !from_.all.isEmpty && from_.all.all fun one => (one.setting? last).isNone then throw ⟨"X.681, 15.13", "no object has anything there"⟩
        let some field := class_.field? last | throw ⟨"X.681, 9.13", s!"`&{last}` is no field of `{class_.key}`"⟩
        match caseOfField? from_.isOne field, field with
        | none, _ => throw ⟨"X.681, 15.11", s!"Table 1 has no notation for a {field.said} of {if from_.isOne then "an object" else "a set of objects"}"⟩
        | some "TypeFromObject", _ => match from_.all.head?.bind (·.setting? last) with
          | some (.type place type) => form spec fuel place type
          | _ => throw ⟨"X.681, 15.5", "this is no type"⟩
        -- A set of values that objects have is the field's type with a table as its constraint (X.681, 15.7 and 15.8): the table of the set, or of a set with
        -- the one object, which gets no more.
        | some "ValueSetFromObjects", .value _ type _ _ | some "ValueSetFromObjects", .valueSet _ type _ =>
          let sign (text : String) : Token := ⟨"", text, .sign text⟩
          let objects := first ++ path.dropLast.flatMap fun name => [sign ".", ⟨"", "&" ++ name, .field name⟩]
          let inner ← form spec fuel class_.scope type
          return { inner with constraints := inner.constraints ++ [(scope, .mk (.relation ([sign "{"] ++ objects ++ [sign "}"]) []) none)]
                              field := (class_.scope, .field ⟨none, class_.key⟩ none [last]), class_ := some class_ }
        | _, _ => throw ⟨"X.681, 15.5", "this is no type and no set of values"⟩
    -- A sequence of the identifier and of a value of its type, with tag 8 (X.681, C.4 to C.7).
    | .instanceOf name =>
      let inside := Scope.mk { scope.module with tags := .explicit, encoding := "TAG" } scope.actual
      let own ← form spec fuel inside (.sequence (.mk
        [.one "type-id" (.field name none ["id"]) .required,
         .one "value" (.tagged false none [⟨"", "0", .number "0"⟩] none (.field name none ["Type"])) .required] none none none))
      return { own with tags := [universal 8], builtin := "InstanceOfType" }

/-- A reference as it is written, for what looks it up by its items. -/
def writtenOf (own : Ref) (arguments : Option (List Written)) : Result Written :=
  let sign (text : String) : Token := ⟨"", text, .sign text⟩
  let name (text : String) : Token := ⟨"", text, .name text⟩
  .ok ((match own.module with
    | some module => [name module, sign "."]
    | none => []) ++ [name own.name] ++ match arguments with
    | none => []
    | some all => [sign "{"] ++ ((all.map fun one => sign "," :: one).flatten.drop 1) ++ [sign "}"])

/-- A component's type, with the tag that it gets by its place if tagging is automatic: an implicit one but on what has no tag (X.680, 25.10, 29.5
and 31.2.7). -/
def componentForm (spec : Spec) (fuel : Nat) (own : Component) : Result Form := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let inner ← form spec fuel own.scope own.type
    let inner := { inner with constraints := inner.constraints ++ own.constraints }
    match own.automatic with
    | none => return inner
    | some n =>
      let isDummy : Bool := match own.type with
        | .defined name none | .constrained (.defined name none) _ => name.module.isNone && own.scope.actual.any (·.1 == name.name)
        | _ => false
      return inner.tag ⟨.context, n⟩ (inner.tags.isEmpty || isDummy)

/-- The components of a type in their places. `kind` is 0 for a sequence, 1 for a set and 2 for a choice. First it's settled whether tagging is
automatic (X.680, 25.4), then `COMPONENTS OF` gives way to the root of its type, without that one's marker, additions or constraints (X.680,
25.5 and 27.2), and then come the numbers: from 0 on for the root, and on from there for what was added (X.680, 25.10 and 29.5). -/
def members (spec : Spec) (fuel : Nat) (scope : Scope) (kind : Nat) (own : Lists) : Result Members := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let .mk first more last _ := own
    let isAutomatic := isAutomatic scope own
    -- In a module with automatic tags the additions have none by hand where the root has none (X.680, 25.9 and 29.4).
    if scope.module.tags == .automatic && !isAutomatic && (partsOf (first ++ last.getD [])).all fun (_, type, _) => !type.isTagged scope.module.encoding then
      throw ⟨if kind = 2 then "29.4" else "25.9", "an addition has a tag and the root has none"⟩
    let place (part : Part) : Result (List Component) := do
      match part with
      | .one name type presence => return [{ name, scope, type, presence }]
      | .group _ _ => return []
      | .componentsOf type => match (← form spec fuel scope type).kind, kind with
        | .sequence own, 0 | .set own, 1 =>
          if kind = 0 && own.root.isEmpty then throw ⟨"25.5", "the type has no component"⟩ else return own.root
        | _, _ => throw ⟨if kind = 1 then "27.2" else "25.5", "COMPONENTS OF is not for this type"⟩
    let first ← first.mapM place
    let last ← (last.getD []).mapM place
    let more ← match more with
      -- (X.680, 13.4)
      | none => pure (if scope.module.isExtensible then some [] else none)
      | some all => some <$> all.mapM fun
        | .group version parts => do return Addition.group version (← parts.mapM place).flatten
        | part => do
          match ← place part with
          | [one] => return Addition.one one
          | all => return Addition.group none all
    let own : Members := { first := first.flatten, more, last := last.flatten }
    if !(twice (own.all.map (·.name))).isEmpty then
      throw ⟨if kind = 2 then "29.10" else "25.14", s!"`{((twice (own.all.map (·.name))).head?).getD ""}` stands there twice"⟩
    if !isAutomatic then return own
    let number (from_ : Nat) (all : List Component) : List Component := all.zipIdx.map fun (one, i) => { one with automatic := some (from_ + i) }
    let first := number 0 own.first
    let last := number first.length own.last
    let rec behind : Nat → List Addition → List Addition
      | _, [] => []
      | n, .one one :: rest => .one { one with automatic := some n } :: behind (n + 1) rest
      | n, .group version all :: rest => .group version (number n all) :: behind (n + all.length) rest
    return { first, last, more := own.more.map (behind (first.length + last.length)) }
end

/-- The type of the values of EMBEDDED PDV, EXTERNAL and CHARACTER STRING, with automatic tags (X.680, 36.4, 36.5, 37.4, 37.5, 44.4 and 44.5). -/
def Kind.associated? : Kind → Option (Scope × Ty)
  | .embeddedPdv => (associated Gen.associatedEmbeddedPdv).map (.mk (ownModule .automatic) [], ·)
  | .external => (associated Gen.associatedExternal).map (.mk (ownModule .automatic) [], ·)
  | .characterString => (associated Gen.associatedCharacterString).map (.mk (ownModule .automatic) [], ·)
  | _ => none

/-- What a type of a module is, by its name. -/
def Spec.type? (own : Spec) (module name : String) : Result Form := do
  let some module := own.modules.find? (·.name == module) | throw ⟨"13.10", s!"`{module}` is no module that is here"⟩
  form own own.fuel (.mk module []) (.defined ⟨none, name⟩ none)

end Crypto.Asn1
