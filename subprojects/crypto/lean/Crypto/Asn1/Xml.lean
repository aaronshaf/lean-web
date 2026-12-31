import Crypto.Asn1.Lexical

/-!
# The items of values in XML

X.680, 12.11 to 12.36 has items for values that are written in XML (X.680, 16.2 and 17.7). Which of them some characters are depends on the
type of the value: `10` can be a number, two bits, one octet or a string of two characters. So `xmlValueOf` reads what stands between tags
by the type that governs it, from the elements that `nodesHere` finds.

A comment names a sentence of X.680 by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Asn1

/-! ## Strings of characters -/

/-- Whether a character can stand in an `xmlcstring`: a tabulation, line feed, carriage return, or one from 32 to 55295, from 57344 to 65533,
and from 65536 to 1114111 (X.680, 12.15.1). -/
def isXmlCharacter (code : Nat) : Bool :=
  [9, 10, 13].contains code || 32 ≤ code && code ≤ 55295 || 57344 ≤ code && code ≤ 65533 || 65536 ≤ code && code ≤ 1114111

/-- The number of a character reference: decimal digits, or an `x` and hexadecimal ones, with nothing else (X.680, 12.15.8). -/
def reference? (text : List Char) : Option Nat :=
  let digits (base : Nat) (own : List Char) : Option Nat :=
    if own.isEmpty then none else own.foldlM (fun n c => (halfOctet? c).bind fun d => if d < base then some (base * n + d) else none) 0
  match text with
  | 'x' :: own => digits 16 own
  | own => digits 10 own

/-- What an escape sequence between `&` and `;` stands for: `amp`, `lt`, `gt` or the number of a character (X.680, 12.15.4 and 12.15.8). It
has no white space (X.680, 12.15.4, sentence 2; 12.15.8, sentence 2). -/
def entity? (own : List Char) : Option Nat :=
  if own == "amp".toList then some 38
  else if own == "lt".toList then some 60
  else if own == "gt".toList then some 62
  else match own with
    -- Only a character that can stand in an `xmlcstring` has a reference (X.680, 12.15.8, sentence 1).
    | '#' :: number => (reference? number).filter isXmlCharacter
    | _ => none

/-- The codes of the characters that an `xmlcstring` stands for, or none when it is none: `&`, `<` and `>` only stand in escape sequences (X.680,
12.15.2), a control character is written as Table 3 has it (X.680, 12.15.5), and every other one as itself or by its number (X.680, 12.15.3
and 12.15.8). In a module there are no two hyphens and no stroke beside an asterisk, for these would be comments (X.680, 12.15.6 and
12.15.7); in an encoding they can stand there. -/
def xmlcstring? (isInModule : Bool) (text : List Char) : Option (List Nat) :=
  go (text.length + 1) text
where
  go : (fuel : Nat) → List Char → Option (List Nat)
    | 0, _ => none
    | _, [] => some []
    | fuel + 1, c :: rest =>
      if c == '&' then
        let own := rest.takeWhile (· != ';')
        match entity? own, rest.drop own.length with
        | some code, ';' :: more => (go fuel more).map (code :: ·)
        | _, _ => none
      else if c == '<' then
        let own := rest.takeWhile (· != '>')
        match Gen.escapes.find? (·.2 == String.ofList (c :: own) ++ ">") with
        | some (code, _) => (go fuel (rest.drop (own.length + 1))).map (code :: ·)
        | none => none
      else if c == '>' || !isXmlCharacter c.toNat then none
      else if isInModule && (rest.head?.any fun next =>
        c == '-' && next == '-' || c == '/' && next == '*' || c == '*' && next == '/') then none
      else (go fuel rest).map (c.toNat :: ·)

/-- An `xmlcstring` for characters: the ones that cannot stand there are written by Table 3 or as escape sequences, and in a module so is the
second of two that would be a comment (X.680, 12.15.4 to 12.15.8; 41.10). `before` is the character before them. -/
def writeXmlcstring (isInModule : Bool) (before : Option Nat) : List Nat → String
  | [] => ""
  | code :: more =>
    let isComment := isInModule && before.any fun last =>
      last = 45 && code = 45 || last = 47 && code = 42 || last = 42 && code = 47
    let own := match Gen.escapes.find? (·.1 == code) with
      | some (_, tag) => tag
      | none =>
        if code = 38 then "&amp;" else if code = 60 then "&lt;" else if code = 62 then "&gt;"
        else if isComment || !isXmlCharacter code then s!"&#{code};"
        else (Char.ofNat code).toString
    own ++ writeXmlcstring isInModule (some code) more

/-! ## Tags -/

/-- A piece of a value in XML: an element with the characters of its tag between `<` and `>`, and what is in it, or characters between tags. An
empty-element tag ends with a stroke, and says the same as two tags with nothing between them (X.680, 17.8). -/
inductive Node where
  | element (tag : String) (inside : List Node)
  | text (own : String)
deriving Repr, Inhabited

/-- Characters without the white space before and behind them, which can stand between any two items (X.680, 12.1.4, sentence 2). -/
def withoutWhite (own : String) : String :=
  String.ofList ((own.toList.dropWhile isWhite).reverse.dropWhile isWhite).reverse

/-- Whether an element is written as one tag. -/
def Node.isOneTag : Node → Bool
  | .element tag _ => tag.toList.getLast? == some '/'
  | .text _ => false

/-- The name of an element. -/
def Node.name : Node → String
  | .element tag _ => withoutWhite (if tag.toList.getLast? == some '/' then (tag.dropEnd 1).toString else tag)
  | .text _ => ""

def Node.inside : Node → List Node
  | .element _ inside => inside
  | .text _ => []

/-- White space between tags. -/
def Node.isBlank : Node → Bool
  | .text own => own.toList.all isWhite
  | _ => false

/-- The pieces from here on, up to the end tag of what they are in. -/
def nodesHere : (fuel : Nat) → List Char → Option (List Node × List Char)
  | 0, _ => none
  | fuel + 1, text => match text with
    | [] => some ([], [])
    | '<' :: '/' :: _ => some ([], text)
    | '<' :: rest => do
      let tag := rest.takeWhile (· != '>')
      let '>' :: rest := rest.drop tag.length | none
      if tag.getLast? == some '/' then
        let (more, left) ← nodesHere fuel rest
        return (.element (String.ofList tag) [] :: more, left)
      else
        let (inside, left) ← nodesHere fuel rest
        let '<' :: '/' :: rest := left | none
        let ending := rest.takeWhile (· != '>')
        let '>' :: rest := rest.drop ending.length | none
        -- Both tags have the same name (X.680, 16.2, 17.13, 26.3 and 29.11).
        guard (withoutWhite (String.ofList ending) == withoutWhite (String.ofList tag))
        let (more, left) ← nodesHere fuel rest
        return (.element (String.ofList tag) inside :: more, left)
    | _ => do
      let own := text.takeWhile (· != '<')
      let (more, left) ← nodesHere fuel (text.drop own.length)
      return (.text (String.ofList own) :: more, left)

/-- What a text in XML has. -/
def nodesOf (text : String) : Option (List Node) :=
  match nodesHere (text.length + 1) text.toList with
  | some (own, []) => some own
  | _ => none

/-- The characters of a string as they are written: control characters are tags there (X.680, 12.15.5). -/
def writtenOfNodes (own : List Node) : Option (List Char) :=
  (own.mapM fun (one : Node) => match one with
    | .text own => some own.toList
    | .element tag _ => if tag.toList.getLast? == some '/' then some ('<' :: tag.toList ++ ['>']) else none).map List.flatten

/-- The type that a tag names when it is no reference: those of Table 4 that need nothing more to be a type, and the types with names of their
own (X.680, 12.36.2 and 12.36.3). In a module the ones that would need more are not there (X.680, 14.3). -/
def builtinTags : List (String × String) :=
  (Gen.xmlTypeNames.filterMap fun (production, name) => name.map (production, ·)).filter fun (_, name) =>
    !["CHOICE", "ENUMERATED", "SEQUENCE", "SEQUENCE_OF", "SET", "SET_OF"].contains name

/-- A name of a type as a tag: a low line before one that begins with `XML` (X.680, 14.2, sentence 4). -/
def tagOfName (name : String) : String :=
  if "XML".toList.isPrefixOf name.toList then "_" ++ name else name

/-- The name of a type from a tag. -/
def nameOfTag (tag : String) : String :=
  if "_XML".toList.isPrefixOf tag.toList then (tag.drop 1).toString else tag

end Crypto.Asn1
