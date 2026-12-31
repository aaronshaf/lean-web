import Crypto.Asn1.Parse
import Crypto.Gen.Asn1.Pieces
import Crypto.Gen.Asn1.X680
import Crypto.Gen.Asn1.X681
import Crypto.Gen.Asn1.X682
import Crypto.Gen.Asn1.X683

/-!
# ASN.1's grammar, whole

The productions of X.680 with those that X.681, X.682 and X.683 give for the names that X.680 leaves to them (X.680, 13.21, 14.1, 17.2,
17.3, 17.11, 49.6 and 50.6; X.681, 6; X.682, 6; X.683, 6), and the two whose productions other texts have: what stands in an encoding prefix
and in a section for an encoding is any item but the ones that end them (X.680, 31.3.2 and 54.4).
-/

namespace Crypto.Asn1

/-- What stands in an encoding prefix: any items without brackets (X.680, 31.3.2, sentence 1). -/
def encodingInstruction : Production := ⟨"EncodingInstruction", [[.name "inPrefix"], [.name "inPrefix", .name "EncodingInstruction"]]⟩

/-- What stands in a section for an encoding: any items without END and ENCODING-CONTROL (X.680, 54.4). -/
def encodingInstructions : Production :=
  ⟨"EncodingInstructionAssignmentList", [[empty], [.name "inSection", .name "EncodingInstructionAssignmentList"]]⟩

/-- All productions, as the texts have them. -/
def productions : List Production :=
  Gen.X680.productions ++ Gen.X681.productions ++ Gen.X682.productions ++ Gen.X683.productions ++
    [encodingInstruction, encodingInstructions]

/-- The types that have a reserved word as their name although they are written as references (X.680, 45.1 with 46.1, 47.1 and 48.1). -/
def usefulTypes : List String := ["GeneralizedTime", "UTCTime", "ObjectDescriptor"]

/-- Whether a quoted string is a resource identifier, with its strokes and labels: `IRIValue` begins with a stroke, `RelativeIRIValue` with a
label (X.680, 34.3 and 35.3). -/
def isIri (isRelative : Bool) (text : String) : Bool :=
  let own := labels text
  let own := if isRelative then ⟨"", "/", .sign "/"⟩ :: own else own
  !own.isEmpty && go own
where
  go : List Token → Bool
    | stroke :: label :: more => stroke.item == .sign "/" && (isIntegerLabel label.text || isOtherLabel label.text) && go more
    | rest => rest.isEmpty

/-- Which items the names are that are no productions. A resource identifier is one item here, for its quotation marks are those of a string;
`isIri` reads what is in it by the productions of 34.3 and 35.3. A value in XML is one, too (X.680, 16.2). -/
def isA (item : Item) (name : String) : Bool :=
  match name with
  | "inPrefix" => item != .sign "[" && item != .sign "]"
  | "inSection" => item != .name "END" && item != .name "ENCODING-CONTROL"
  | "usefultype" => match item with
    | .name text => usefulTypes.contains text
    | _ => false
  | "IRIValue" => match item with
    | .quoted text => isIri false text
    | _ => false
  | "RelativeIRIValue" => match item with
    | .quoted text => isIri true text
    | _ => false
  | "XMLTypedValue" => match item with
    | .xml _ => true
    | _ => false
  | _ => item.isA name

/-- The productions that are one item of `scan` each: what is in it is read when its type is known. -/
def wholeItems : List String := ["IRIValue", "RelativeIRIValue", "XMLTypedValue"]

/-- ASN.1's grammar, without shorthands, for the items of `scan`. -/
def grammar : Grammar where
  productions := ((productions.filter fun own => !wholeItems.contains own.name).flatMap fun own =>
    if own.name == "UsefulType" then [⟨"UsefulType", [[.name "usefultype"]]⟩] else own.plain).eraseDups
  isA

/-- The names of X.680 that were no reserved words in 1988, so that modules of that time give them a type themselves (see RFC 5280, A.1). -/
def newTypes : List String := ["UniversalString", "BMPString", "UTF8String"]

/-- The grammar of modules that are written as ASN.1 was in 1988, by Recommendation X.208, which X.680 replaced: `ANY` and `ANY DEFINED BY`,
and names that are reserved words only since then. RFC 5280 and others have such modules, and say so. -/
def old : Grammar where
  productions := ⟨"AnyType", [[.word "ANY"], [.word "ANY", .word "DEFINED", .word "BY", .name "identifier"]]⟩ ::
    grammar.productions.map fun own => if own.name == "BuiltinType" then { own with alternatives := own.alternatives ++ [[.name "AnyType"]] } else own
  isA item name := match item, name with
    | .name text, "typereference" => text != "ANY" && (newTypes.contains text || isA item name)
    | _, _ => isA item name

/-- The same, for the search. -/
def table : Table := .of grammar

def oldTable : Table := .of old

/-- In the syntax that a class gives its objects, two brackets side by side are two items and not one (X.681, 10.5, note 2). `depth` says how
many braces are open since `WITH SYNTAX`. -/
def splitBrackets : (depth : Option Nat) → List Token → List Token
  | _, [] => []
  | depth, token :: more =>
    let next : Option Nat := match depth, token.item with
      | none, .name "SYNTAX" => some 0
      | some n, .sign "{" => some (n + 1)
      | some n, .sign "}" => if n ≤ 1 then none else some (n - 1)
      | depth, _ => depth
    match token.item with
    | .sign "[[" => if depth.isSome then ⟨token.before, "[", .sign "["⟩ :: ⟨"", "[", .sign "["⟩ :: splitBrackets next more
        else token :: splitBrackets next more
    | .sign "]]" => if depth.isSome then ⟨token.before, "]", .sign "]"⟩ :: ⟨"", "]", .sign "]"⟩ :: splitBrackets next more
        else token :: splitBrackets next more
    | _ => token :: splitBrackets next more

/-- What items are as this production. -/
def readTokens (start : String) (tokens : List Token) (table : Table := table) : Except String Tree :=
  let tokens := splitBrackets none tokens
  match table.parse start tokens with
  | .error why => throw s!"behind {why.read} items: {(tokens.drop why.read).head?.map (·.text)}"
  | .ok tree => return tree

/-- What a text is as this production, with what stands behind its last item. -/
def read (start text : String) (table : Table := table) : Except String (Tree × String) := do
  match scan text with
  | .error (why, place) => throw s!"{why.what} at {place} ({why.rule})"
  | .ok (tokens, left) => return (← readTokens start tokens table, left)

end Crypto.Asn1
