import Crypto.Asn1.Lexical

/-!
# Regular expressions

X.680, Annex A: patterns for strings, as `PATTERN` has them (X.680, 51.9). They are read here into a small tree, and `matches` says whether a whole
string is one of those that the pattern describes.

A comment names a sentence of X.680 by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Asn1

/-- A pattern (X.680, A.1.1). A set of characters is what it holds. -/
inductive Regex where
  | empty
  | set (isIn : Nat → Bool)
  /-- Where a word begins or ends (X.680, A.2.7, sentence 4). -/
  | boundary
  | sequence (a b : Regex)
  | choice (a b : Regex)
  /-- At least `least` times, and at most `most` if there is a limit (X.680, A.2.10). -/
  | times (own : Regex) (least : Nat) (most : Option Nat)
instance : Inhabited Regex := ⟨.empty⟩

/-- Letters and digits (X.680, A.2.6, sentence 3). -/
def isWordCharacter (code : Nat) : Bool :=
  (48 ≤ code && code ≤ 57) || (65 ≤ code && code ≤ 90) || (97 ≤ code && code ≤ 122)

def isWhiteCode (code : Nat) : Bool := [9, 10, 11, 12, 13, 32, 160].contains code

def isNewlineCode (code : Nat) : Bool := [10, 11, 12, 13].contains code

/-- Which characters a name stands for in `\\N{name}` (X.680, A.2.4). -/
abbrev Named := String → Option (Nat → Bool)

/-- A number from digits, and what is behind them. -/
def numberHere (text : List Char) : Option (Nat × List Char) :=
  let own := text.takeWhile Char.isDigit
  if own.isEmpty then none else some (own.foldl (fun n c => 10 * n + (c.toNat - 48)) 0, text.drop own.length)

/-- `{group,plane,row,cell}` from behind its brace on: the character of that cell (X.680, A.2.3 and 41.8). -/
def quadrupleHere (text : List Char) : Option (Nat × List Char) := do
  let (group, ',' :: rest) ← numberHere text | none
  let (plane, ',' :: rest) ← numberHere rest | none
  let (row, ',' :: rest) ← numberHere rest | none
  let (cell, '}' :: rest) ← numberHere rest | none
  guard (group < 128 && plane < 256 && row < 256 && cell < 256)
  return (16777216 * group + 65536 * plane + 256 * row + cell, rest)

/-- What stands for one character with a backslash or a brace before it, in a list or outside of one (X.680, A.2.1, A.2.3, A.2.4, A.2.6 to
A.2.8): a class of characters, or any other character as itself. -/
def classHere (named : Named) (text : List Char) : Option ((Nat → Bool) × List Char) :=
  match text with
  | '\\' :: 'd' :: rest => some (fun code => 48 ≤ code && code ≤ 57, rest)
  | '\\' :: 'w' :: rest => some (isWordCharacter, rest)
  | '\\' :: 't' :: rest => some ((· == 9), rest)
  | '\\' :: 'n' :: rest => some (isNewlineCode, rest)
  | '\\' :: 'r' :: rest => some ((· == 13), rest)
  | '\\' :: 's' :: rest => some (isWhiteCode, rest)
  | '\\' :: 'N' :: '{' :: rest =>
    let name := rest.takeWhile (· != '}')
    (named (String.ofList name)).map fun own => (own, rest.drop (name.length + 1))
  -- Any other character is itself behind a backslash, a letter too (X.680, A.2.8, sentence 1, and its fourth example).
  | '\\' :: c :: rest => if c == 'b' then none else some ((· == c.toNat), rest)
  | '{' :: rest => (quadrupleHere rest).map fun (code, rest) => ((· == code), rest)
  | _ => none

/-- A single character here, where it can be the end of a range: as itself, quoted, or as a quadruple. -/
def characterHere (text : List Char) : Option (Nat × List Char) :=
  match text with
  | '\\' :: 't' :: rest => some (9, rest)
  | '\\' :: 'r' :: rest => some (13, rest)
  | '\\' :: c :: rest => if "dwnsNb".toList.contains c then none else some (c.toNat, rest)
  | '{' :: rest => quadrupleHere rest
  | c :: rest => some (c.toNat, rest)
  | [] => none

/-- The characters of a list up to its `]` (X.680, A.2.2): single ones, ranges by the order of their numbers, and classes. A `]` right at the
beginning is one of them, and so is a hyphen at either end. `isFirst` says that nothing stands before. -/
def listHere (named : Named) : (fuel : Nat) → (isFirst : Bool) → List Char → Option ((Nat → Bool) × List Char)
  | 0, _, _ => none
  | fuel + 1, isFirst, text =>
    let go (own : Nat → Bool) (rest : List Char) : Option ((Nat → Bool) × List Char) :=
      (listHere named fuel false rest).map fun (more, rest) => (fun code => own code || more code, rest)
    match text with
    | [] => none
    | ']' :: rest => if isFirst then go (· == 93) rest else some (fun _ => false, rest)
    | _ =>
      let isRange : Option (Nat × Nat × List Char) := match characterHere text with
        | some (low, '-' :: rest) => match rest with
          | ']' :: _ => none
          -- A class is no end of a range (X.680, A.2.2, sentence 3).
          | '\\' :: c :: _ => if "dwnsN".toList.contains c then none else (characterHere rest).map fun (high, rest) => (low, high, rest)
          | _ => (characterHere rest).map fun (high, rest) => (low, high, rest)
        | _ => none
      match isRange with
      | some (low, high, rest) => if low ≤ high then go (fun code => low ≤ code && code ≤ high) rest else none
      | none => match classHere named text with
        | some (own, rest) => go own rest
        | none => match text with
          | '\\' :: _ => none
          -- A hyphen is itself at either end of a list (X.680, A.2.2, sentence 6), and else stands between the ends of a range.
          | '-' :: rest => if isFirst || rest.head? == some ']' then go (· == 45) rest else none
          -- A character with a hyphen behind it begins a range, unless the hyphen is the last one of the list.
          | c :: '-' :: rest => if rest.head? == some ']' then go (· == c.toNat) ('-' :: rest) else none
          | c :: rest => go (· == c.toNat) rest
          | [] => none

mutual
/-- Alternatives (X.680, A.2.9), which bind least of all (X.680, A.2.11). -/
def choicesHere (named : Named) : (fuel : Nat) → List Char → Option (Regex × List Char)
  | 0, _ => none
  | fuel + 1, text => do
    let (own, rest) ← sequenceHere named fuel text
    match rest with
    | '|' :: rest =>
      -- Each alternative is a regular expression, which has something in it (X.680, A.2.9).
      guard (rest.length + 1 < text.length)
      -- (X.680, A.2.10, sentence 10): nothing stands behind the last one, in a group or at the end.
      guard !(rest.isEmpty || rest.head? == some ')')
      let (other, rest) ← choicesHere named fuel rest
      return (.choice own other, rest)
    | _ => return (own, rest)

/-- Items one behind the other (X.680, A.1.3). -/
def sequenceHere (named : Named) : (fuel : Nat) → List Char → Option (Regex × List Char)
  | 0, _ => none
  | fuel + 1, text => match text with
    | [] | ')' :: _ | '|' :: _ => some (.empty, text)
    | _ => do
      let (own, rest) ← itemHere named fuel text
      let (own, rest) ← repeated own rest
      let (more, rest) ← sequenceHere named fuel rest
      return (.sequence own more, rest)

/-- One item: a list, a group in parentheses, which is not empty (X.680, A.2.12, sentence 3), a character or a class. No operator for repeating
stands where an item has to begin (X.680, A.2.10, sentence 9). -/
def itemHere (named : Named) : (fuel : Nat) → List Char → Option (Regex × List Char)
  | 0, _ => none
  | fuel + 1, text => match text with
    | '[' :: '^' :: rest => (listHere named (rest.length + 1) true rest).map fun (own, rest) => (.set fun code => !own code, rest)
    | '[' :: rest => (listHere named (rest.length + 1) true rest).map fun (own, rest) => (.set own, rest)
    | '(' :: ')' :: _ => none
    | '(' :: rest => do
      let (own, ')' :: rest) ← choicesHere named fuel rest | none
      return (own, rest)
    | '.' :: rest => some (.set fun code => !isNewlineCode code, rest)
    | '\\' :: 'b' :: rest => some (.boundary, rest)
    | '\\' :: _ | '{' :: _ => (classHere named text).map fun (own, rest) => (.set own, rest)
    | c :: rest => if "*+?#]}".toList.contains c then none else some (.set (· == c.toNat), rest)
    | [] => none

/-- With an operator for repeating behind it, if there is one, and only one (X.680, A.2.10). -/
def repeated (own : Regex) (text : List Char) : Option (Regex × List Char) :=
  match text with
  | '*' :: rest => last (.times own 0 none) rest
  | '+' :: rest => last (.times own 1 none) rest
  | '?' :: rest => last (.times own 0 (some 1)) rest
  | '#' :: '(' :: ',' :: rest => match numberHere rest with
    | some (most, ')' :: rest) => last (.times own 0 (some most)) rest
    | _ => none
  | '#' :: '(' :: rest => match numberHere rest with
    | some (n, ')' :: rest) => last (.times own n (some n)) rest
    | some (least, ',' :: ')' :: rest) => last (.times own least none) rest
    | some (least, ',' :: rest) => match numberHere rest with
      | some (most, ')' :: rest) => if least ≤ most then last (.times own least (some most)) rest else none
      | _ => none
    | _ => none
  | '#' :: c :: rest => if c.isDigit then last (.times own (c.toNat - 48) (some (c.toNat - 48))) rest else none
  | '#' :: [] => none
  | _ => some (own, text)
where
  last (own : Regex) (rest : List Char) : Option (Regex × List Char) :=
    if rest.head?.any fun c => "*+?#".toList.contains c then none else some (own, rest)
end

/-- A pattern from its text, all of it. The end of a line in it, with the white space around it, stands for nothing (X.680, A.2.1, sentence 42), as
in any `cstring`, whose two quotation marks are one already (X.680, A.2.8, sentence 2). -/
def Regex.read (named : Named) (text : List Char) : Option Regex :=
  let text := joinLines text
  match choicesHere named (4 * text.length + 4) text with
  | some (own, []) => some own
  | _ => none

/-- Whether a word begins or ends at a place: just one side of it is a character of a word (X.680, A.2.7, sentence 4). -/
def isBoundary (text : Array Nat) (place : Nat) : Bool :=
  let isWord (i : Nat) : Bool := (text[i]?).any isWordCharacter
  (0 < place && isWord (place - 1)) != isWord place

/-- Where a pattern can end when it begins at these places. -/
def Regex.ends (text : Array Nat) : (fuel : Nat) → Regex → List Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, own, from_ => match own with
    | .empty => from_
    | .set isIn => from_.filterMap fun i => if (text[i]?).any isIn then some (i + 1) else none
    | .boundary => from_.filter (isBoundary text)
    | .sequence a b => b.ends text fuel (a.ends text fuel from_)
    | .choice a b => (a.ends text fuel from_ ++ b.ends text fuel from_).eraseDups
    | .times own least most =>
      -- No round goes back, so among more rounds than there are places one stays where it is, and one such more or less makes no difference: more of them
      -- than that are as good as that many.
      let (least, most) := if least ≤ text.size + 1 then (least, most) else (text.size + 1, some (text.size + 1))
      let rec go : (rounds : Nat) → (done : Nat) → (now found : List Nat) → List Nat
        | 0, _, _, found => found
        | rounds + 1, done, now, found =>
          let found := if least ≤ done then (found ++ now).eraseDups else found
          if now.isEmpty || most.any (· ≤ done) then found
          else
            let next := own.ends text fuel now
            -- With enough of them done, places that were there before bring nothing more.
            let next := if least ≤ done then next.filter fun i => !found.contains i else next
            go rounds (done + 1) next found
      go (least + text.size + 2) 0 from_ []

/-- How many levels a pattern has. -/
def Regex.depth : Regex → Nat
  | .sequence a b | .choice a b => max a.depth b.depth + 1
  | .times own _ _ => own.depth + 1
  | _ => 1

/-- Whether all of a string is what a pattern describes (X.680, 51.9.2, sentences 1 and 2; A.2.1, sentence 33). -/
def Regex.matches (own : Regex) (text : List Nat) : Bool :=
  (own.ends text.toArray (own.depth + 1) [0]).contains text.length

end Crypto.Asn1
