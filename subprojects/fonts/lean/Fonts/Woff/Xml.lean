/-!
# XML, as far as metadata has it

The metadata of a WOFF file is well-formed XML in UTF-8 (WOFF 1.0 §7). This reads what is well-formed by Extensible Markup Language 1.0, Fifth Edition: elements with
attributes, character data with its references, CDATA sections, comments, processing instructions, and a document type whose declarations are read over. A reference to an
entity that only a declaration could define stops the reader: the document is not read then. The project's reader of XML takes the place of this one when it is there.
-/

namespace Fonts.Woff.Xml

/-- An element, or characters between elements. -/
inductive Node where
  | element (name : String) (attributes : List (String × String)) (children : List Node)
  | text (content : String)
deriving Inhabited

/-- Whether something is a name's first character, and one behind that (XML §2.3, `NameStartChar` and `NameChar`). -/
def isNameStart (c : Char) : Bool :=
  let n := c.toNat
  c = ':' || c = '_' || c.isAlpha || [(0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x2FF), (0x370, 0x37D), (0x37F, 0x1FFF), (0x200C, 0x200D), (0x2070, 0x218F), (0x2C00, 0x2FEF),
    (0x3001, 0xD7FF), (0xF900, 0xFDCF), (0xFDF0, 0xFFFD), (0x10000, 0xEFFFF)].any fun (a, b) => a ≤ n && n ≤ b
def isName (c : Char) : Bool :=
  let n := c.toNat
  isNameStart c || c = '-' || c = '.' || c.isDigit || n = 0xB7 || (0x300 ≤ n && n ≤ 0x36F) || n = 0x203F || n = 0x2040

/-- A character that a document can have (XML §2.2, `Char`). -/
def isChar (c : Char) : Bool := let n := c.toNat; n = 9 || n = 10 || n = 13 || (0x20 ≤ n && n ≤ 0xD7FF) || (0xE000 ≤ n && n ≤ 0xFFFD) || 0x10000 ≤ n

def isSpace (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = '\r'

/-- What is left of a document. -/
abbrev Rest := List Char

/-- What stands behind some characters, if they are next. -/
def after? (prefix_ : String) (s : Rest) : Option Rest := go prefix_.toList s
where go : List Char → Rest → Option Rest
  | [], s => some s
  | _, [] => none
  | a :: more, b :: s => if a = b then go more s else none

def skipSpace (s : Rest) : Rest := s.dropWhile isSpace

/-- Everything up to some characters, and what is behind them. -/
def upTo? (end_ : String) : Rest → Option (Rest × Rest)
  | [] => (after? end_ []).map ([], ·)
  | c :: s => match after? end_ (c :: s) with
    | some rest => some ([], rest)
    | none => (upTo? end_ s).map fun (own, rest) => (c :: own, rest)

def name? (s : Rest) : Option (String × Rest) := match s with
  | c :: _ => if isNameStart c then some (.ofList (s.takeWhile isName), s.dropWhile isName) else none
  | [] => none

/-- A character that `&` stands for: one of the five names that every document has, or a number (XML §4.1, §4.6). -/
def reference? (s : Rest) : Option (Char × Rest) := do
  let (own, rest) ← upTo? ";" s
  let digits (base : Nat) (all : Rest) : Option Char := do
    if all.isEmpty then none
    let n ← all.foldlM (init := 0) fun n c => do
      let d ← if c.isDigit then some (c.toNat - 48) else if base = 16 && 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
        else if base = 16 && 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none
      if n * base + d > 0x10FFFF then none else some (n * base + d)
    let c := Char.ofNat n
    if c.toNat = n && isChar c then some c else none
  let c ← match own with
    | '#' :: 'x' :: hex => digits 16 hex
    | '#' :: decimal => digits 10 decimal
    | _ => match String.ofList own with
      | "amp" => some '&'
      | "lt" => some '<'
      | "gt" => some '>'
      | "apos" => some '\''
      | "quot" => some '"'
      | _ => none
  return (c, rest)

/-- The value of an attribute (XML §2.3, `AttValue`, §3.3.3): without `<`, and with a space in the place of each other white space. The fuel is the length of the rest. -/
def value? (quote : Char) : (fuel : Nat) → Rest → Option (List Char × Rest)
  | 0, _ => none
  | fuel + 1, s => match s with
    | [] => none
    | c :: rest =>
      if c = quote then some ([], rest)
      else if c = '<' then none
      else if c = '&' then do
        let (c, rest) ← reference? rest
        let (own, rest) ← value? quote fuel rest
        return (c :: own, rest)
      else if !isChar c then none
      else do
        let (own, rest) ← value? quote fuel rest
        return ((if isSpace c then ' ' else c) :: own, rest)

/-- The attributes of a tag: each has a name of its own (XML §3.1). -/
def attributes? : (fuel : Nat) → Rest → Option (List (String × String) × Rest)
  | 0, _ => none
  | fuel + 1, s =>
    let next := skipSpace s
    match name? next with
    | none => some ([], next)
    | some (name, rest) => do
      -- white space stands in front of each
      if next.length = s.length then none
      let rest ← after? "=" (skipSpace rest)
      let (quote, rest) ← match skipSpace rest with
        | c :: rest => if c = '"' || c = '\'' then some (c, rest) else none
        | [] => none
      let (own, rest) ← value? quote (rest.length + 1) rest
      let (others, rest) ← attributes? fuel rest
      if others.any (·.1 = name) then none
      return ((name, .ofList own) :: others, rest)

/-- What stands between elements and says nothing: comments, in which there are no two hyphens, and processing instructions, none of which is called `xml`. -/
def misc? (s : Rest) : Option (Option Rest) :=
  match after? "<!--" s with
  | some rest => match upTo? "--" rest with
    | some (own, rest) => if own.all isChar then (after? ">" rest).map some else none
    | none => none
  | none => match after? "<?" s with
    | some rest => do
      let (name, rest) ← name? rest
      if name.toLower = "xml" then none
      let (own, rest) ← upTo? "?>" rest
      if own.all isChar && (own.isEmpty || own.head?.any isSpace) then some (some rest) else none
    | none => some none

/-- A document whose lines all end with one character, however they were written, as it is before anything of it is read (XML §2.11). -/
def withLines : List Char → Rest
  | '\r' :: '\n' :: rest => '\n' :: withLines rest
  | '\r' :: rest => '\n' :: withLines rest
  | c :: rest => c :: withLines rest
  | [] => []

/-- What is in an element, up to its end tag. -/
def content? : (fuel : Nat) → (name : String) → Rest → Option (List Node × Rest)
  | 0, _, _ => none
  | fuel + 1, name, s => do
    let text (own : List Char) (r : List Node × Rest) : List Node × Rest := match r with
      | (.text t :: more, rest) => (.text (.ofList own ++ t) :: more, rest)
      | (more, rest) => (.text (.ofList own) :: more, rest)
    match s with
    | [] => none
    | '<' :: '/' :: rest =>
      let (own, rest) ← name? rest
      if own ≠ name then none
      return ([], ← after? ">" (skipSpace rest))
    | '<' :: rest =>
      match after? "<![CDATA[" s with
      | some rest =>
        let (own, rest) ← upTo? "]]>" rest
        if !own.all isChar then none
        text own <$> content? fuel name rest
      | none => match ← misc? s with
        | some rest => content? fuel name rest
        | none =>
          let (own, rest) ← name? rest
          let (attributes, rest) ← attributes? (rest.length + 1) rest
          let (children, rest) ← match after? "/>" rest with
            | some rest => some ([], rest)
            | none => do content? fuel own (← after? ">" rest)
          let (more, rest) ← content? fuel name rest
          return (.element own attributes children :: more, rest)
    | '&' :: rest =>
      let (c, rest) ← reference? rest
      text [c] <$> content? fuel name rest
    | c :: rest =>
      if !isChar c || (after? "]]>" s).isSome then none
      text [c] <$> content? fuel name rest

/-- Everything in front of the first element or behind the last. -/
def miscs? : (fuel : Nat) → Rest → Option Rest
  | 0, s => some s
  | fuel + 1, s =>
    let s := skipSpace s
    match misc? s with
    | none => none
    | some none => some s
    | some (some rest) => miscs? fuel rest

/-- A document type, read over: up to the `>` that is in no brackets and in no quotation marks. -/
def docType? : (fuel : Nat) → (isInside : Bool) → Rest → Option Rest
  | 0, _, _ => none
  | fuel + 1, isInside, s => match s with
    | [] => none
    | '>' :: rest => if isInside then docType? fuel isInside rest else some rest
    | '[' :: rest => docType? fuel true rest
    | ']' :: rest => docType? fuel false rest
    | c :: rest => if c = '"' || c = '\'' then do
        let (_, rest) ← upTo? c.toString rest
        docType? fuel isInside rest
      else match after? "<!--" s with
        | some rest => do
          let (_, rest) ← upTo? "-->" rest
          docType? fuel isInside rest
        | none => docType? fuel isInside rest

/-- The element that a document is, or nothing if it is not well-formed. Its declaration, if there is one, says version 1 and no other encoding than UTF-8. -/
def document? (s : String) : Option Node := do
  let s := withLines s.toList
  let s := (after? "\uFEFF" s).getD s
  let fuel := s.length + 1
  let s ← match after? "<?xml" s with
    | none => some s
    | some rest => do
      let (own, rest) ← attributes? fuel rest
      let rest ← after? "?>" rest
      let isKnown (allowed : List String) : Bool := own.all fun (n, _) => allowed.contains n
      if (own.head?.map (·.1)) ≠ some "version" || !isKnown ["version", "encoding", "standalone"] then none
      if !(own.all fun (n, v) => (n ≠ "version" || v.startsWith "1.") && (n ≠ "encoding" || v.toLower = "utf-8") && (n ≠ "standalone" || v = "yes" || v = "no")) then none
      some rest
  let s ← miscs? fuel s
  let s ← match after? "<!DOCTYPE" s with
    | some rest => do miscs? fuel (← docType? fuel false rest)
    | none => some s
  let rest ← after? "<" s
  let (name, rest) ← name? rest
  let (attributes, rest) ← attributes? fuel rest
  let (children, rest) ← match after? "/>" rest with
    | some rest => some ([], rest)
    | none => do content? fuel name (← after? ">" rest)
  if !(← miscs? fuel rest).isEmpty then none
  return .element name attributes children

end Fonts.Woff.Xml
