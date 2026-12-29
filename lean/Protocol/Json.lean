/-!
# JSON for traces, observations and runners

A small JSON value with a printer and a total reader. The files the project's tools exchange
(`*.choices`, observations) are JSON, so other tools read them without a special parser, and so is what the
runners of the suites are asked and answer (spec 004 FR18, spec 060 FR3). Numbers are
integers: a fraction or an exponent is refused rather than rounded. Core Lean's `Lean.Json` is part
of the compiler's library, which only tactic and code-generation modules may import
(spec 003 FR4).
-/

namespace Protocol

/-- A JSON value. Object fields keep their order. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (items : List Json)
  | obj (fields : List (String × Json))
deriving Repr, BEq, Inhabited

namespace Json

/-! ## Printing -/

/-- A hexadecimal digit. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- One character of a string literal: quotes, backslashes and control characters are escaped. -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c.toNat < 32 then
    ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

/-- A string literal. -/
def printString (s : String) : List Char :=
  '"' :: s.toList.flatMap escapeChar ++ ['"']

mutual
/-- The JSON text of a value, on one line and without spaces. -/
def print : Json → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .num n => (toString n).toList
  | .str s => printString s
  | .arr items => '[' :: printItems items ++ [']']
  | .obj fields => '{' :: printFields fields ++ ['}']
def printItems : List Json → List Char
  | [] => []
  | [j] => print j
  | j :: js => print j ++ ',' :: printItems js
def printFields : List (String × Json) → List Char
  | [] => []
  | [(k, v)] => printString k ++ ':' :: print v
  | (k, v) :: fs => printString k ++ ':' :: print v ++ ',' :: printFields fs
end

mutual
/-- `print` in a loop: `done` is the text before this value, the last character first. What a program prints is an array in its answer, with an item for
each line, and there can be millions (spec 011 FR17). -/
def printOnto (done : List Char) : Json → List Char
  | .null => ['n', 'u', 'l', 'l'].reverseAux done
  | .bool true => ['t', 'r', 'u', 'e'].reverseAux done
  | .bool false => ['f', 'a', 'l', 's', 'e'].reverseAux done
  | .num n => (toString n).toList.reverseAux done
  | .str s => (printString s).reverseAux done
  | .arr items => ']' :: printItemsOnto ('[' :: done) items
  | .obj fields => '}' :: printFieldsOnto ('{' :: done) fields
def printItemsOnto (done : List Char) : List Json → List Char
  | [] => done
  | [j] => printOnto done j
  | j :: js => printItemsOnto (',' :: printOnto done j) js
def printFieldsOnto (done : List Char) : List (String × Json) → List Char
  | [] => done
  | [(k, v)] => printOnto (':' :: (printString k).reverseAux done) v
  | (k, v) :: fs => printFieldsOnto (',' :: printOnto (':' :: (printString k).reverseAux done) v) fs
end

mutual
theorem printOnto_eq (done : List Char) : ∀ j : Json, printOnto done j = (print j).reverse ++ done
  | .null | .bool true | .bool false | .num _ | .str _ => by simp only [printOnto, print, List.reverseAux_eq]
  | .arr items => by simp only [printOnto, print, printItemsOnto_eq _ items, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.append_assoc, List.cons_append]
  | .obj fields => by simp only [printOnto, print, printFieldsOnto_eq _ fields, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.append_assoc, List.cons_append]
theorem printItemsOnto_eq (done : List Char) : ∀ js : List Json, printItemsOnto done js = (printItems js).reverse ++ done
  | [] => rfl
  | [j] => by simp only [printItemsOnto, printItems, printOnto_eq done j]
  | j :: i :: js => by simp only [printItemsOnto, printItems, printOnto_eq done j, printItemsOnto_eq _ (i :: js), List.reverse_append,
      List.reverse_cons, List.nil_append, List.append_assoc, List.cons_append]
theorem printFieldsOnto_eq (done : List Char) : ∀ fs : List (String × Json), printFieldsOnto done fs = (printFields fs).reverse ++ done
  | [] => rfl
  | [(k, v)] => by simp only [printFieldsOnto, printFields, printOnto_eq _ v, List.reverseAux_eq, List.reverse_append, List.reverse_cons,
      List.nil_append, List.append_assoc, List.cons_append]
  | (k, v) :: f :: fs => by simp only [printFieldsOnto, printFields, printOnto_eq _ v, printFieldsOnto_eq _ (f :: fs), List.reverseAux_eq,
      List.reverse_append, List.reverse_cons, List.nil_append, List.append_assoc, List.cons_append]
end

def printByLoop (j : Json) : List Char := (printOnto [] j).reverse

/-- spec 011 FR17: the loop prints the same. -/
@[csimp] theorem print_eq : @print = @printByLoop := by
  funext j; rw [printByLoop, printOnto_eq, List.append_nil, List.reverse_reverse]

instance : ToString Json where
  toString j := String.ofList j.print

/-! ## Reading -/

/-- Drop leading JSON white space. -/
def skipSpace : List Char → List Char
  | c :: cs => if c = ' ' ∨ c = '\n' ∨ c = '\t' ∨ c = '\r' then skipSpace cs else c :: cs
  | [] => []

/-- The value of a hexadecimal digit. -/
def hexValue? (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else none

/-- The number that four hexadecimal digits stand for. -/
def hex4? (a b c d : Char) : Option Nat := do
  return ((((← hexValue? a) * 16 + (← hexValue? b)) * 16 + (← hexValue? c)) * 16 + (← hexValue? d))

/-- The rest of a string literal, after its opening quote; `acc` holds the characters read so far,
newest first. Surrogate pairs become one character; a lone surrogate is refused, since Lean's
strings cannot hold it. It goes along the text itself, so nothing has to count first how much is left. -/
def readString (acc : List Char) : List Char → Except String (String × List Char)
  | [] => .error "unterminated string"
  | '"' :: cs => .ok (String.ofList acc.reverse, cs)
  | '\\' :: c :: cs =>
    match c with
    | '"' => readString ('"' :: acc) cs
    | '\\' => readString ('\\' :: acc) cs
    | '/' => readString ('/' :: acc) cs
    | 'b' => readString (Char.ofNat 8 :: acc) cs
    | 'f' => readString (Char.ofNat 12 :: acc) cs
    | 'n' => readString ('\n' :: acc) cs
    | 'r' => readString ('\r' :: acc) cs
    | 't' => readString ('\t' :: acc) cs
    | 'u' =>
      match cs with
      | a :: b :: c :: d :: cs =>
        match hex4? a b c d with
        | none => .error "bad \\u escape"
        | some n =>
          if n < 0xD800 ∨ 0xDFFF < n then readString (Char.ofNat n :: acc) cs
          else match cs with
            | '\\' :: 'u' :: a :: b :: c :: d :: cs =>
              match hex4? a b c d with
              | none => .error "bad \\u escape"
              | some m =>
                if n < 0xDC00 ∧ 0xDC00 ≤ m ∧ m ≤ 0xDFFF then
                  readString (Char.ofNat (0x10000 + (n - 0xD800) * 0x400 + (m - 0xDC00)) :: acc) cs
                else .error "lone surrogate in a string"
            | '\\' :: 'u' :: _ => .error "bad \\u escape"
            | _ => .error "lone surrogate in a string"
      | _ => .error "bad \\u escape"
    | _ => .error "unknown escape in a string"
  | c :: cs =>
    if c.toNat < 32 then .error "control character in a string" else readString (c :: acc) cs

/-- Digits, and how many were read. -/
def readDigits : List Char → Nat → Nat → Nat × Nat × List Char
  | c :: cs, n, count =>
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then readDigits cs (n * 10 + (c.toNat - 48)) (count + 1)
    else (n, count, c :: cs)
  | [], n, count => (n, count, [])

/-- An integer. Leading zeros, fractions and exponents are refused. -/
def readNumber (cs : List Char) : Except String (Int × List Char) :=
  let (negative, digits) := match cs with
    | '-' :: cs => (true, cs)
    | cs => (false, cs)
  match readDigits digits 0 0 with
  | (_, 0, _) => .error "expected a value"
  | (n, count, rest) =>
    if 1 < count ∧ digits.head? = some '0' then .error "leading zero in a number"
    else match rest with
      | '.' :: _ | 'e' :: _ | 'E' :: _ => .error "only integers are allowed"
      | _ => .ok (if negative then -(n : Int) else n, rest)

mutual
/-- A value at the start of the text, and what follows it. `fuel` bounds the work: twice the length
of the text is enough. -/
def readValue : Nat → List Char → Except String (Json × List Char)
  | 0, _ => .error "text too deeply nested"
  | fuel + 1, cs =>
    match skipSpace cs with
    | 'n' :: 'u' :: 'l' :: 'l' :: cs => .ok (.null, cs)
    | 't' :: 'r' :: 'u' :: 'e' :: cs => .ok (.bool true, cs)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: cs => .ok (.bool false, cs)
    | '"' :: cs => do
      let (s, cs) ← readString [] cs
      return (.str s, cs)
    | '[' :: cs =>
      match skipSpace cs with
      | ']' :: cs => .ok (.arr [], cs)
      | cs => do
        let (items, cs) ← readItems fuel cs
        return (.arr items, cs)
    | '{' :: cs =>
      match skipSpace cs with
      | '}' :: cs => .ok (.obj [], cs)
      | cs => do
        let (fields, cs) ← readFields fuel cs
        return (.obj fields, cs)
    | cs => do
      let (n, cs) ← readNumber cs
      return (.num n, cs)
/-- The items of a nonempty array, up to and including its closing bracket. -/
def readItems : Nat → List Char → Except String (List Json × List Char)
  | 0, _ => .error "text too deeply nested"
  | fuel + 1, cs => do
    let (j, cs) ← readValue fuel cs
    match skipSpace cs with
    | ',' :: cs => do
      let (js, cs) ← readItems fuel cs
      return (j :: js, cs)
    | ']' :: cs => return ([j], cs)
    | _ => .error "expected , or ] in an array"
/-- The fields of a nonempty object, up to and including its closing brace. -/
def readFields : Nat → List Char → Except String (List (String × Json) × List Char)
  | 0, _ => .error "text too deeply nested"
  | fuel + 1, cs =>
    match skipSpace cs with
    | '"' :: cs => do
      let (k, cs) ← readString [] cs
      match skipSpace cs with
      | ':' :: cs => do
        let (v, cs) ← readValue fuel cs
        match skipSpace cs with
        | ',' :: cs => do
          let (fs, cs) ← readFields fuel cs
          return ((k, v) :: fs, cs)
        | '}' :: cs => return ([(k, v)], cs)
        | _ => .error "expected , or } in an object"
      | _ => .error "expected : after a field name"
    | _ => .error "expected a field name"
end

/-- Read a whole text as one value; anything but white space after it is an error. -/
def read (s : String) : Except String Json := do
  let cs := s.toList
  let (j, rest) ← readValue (2 * cs.length + 1) cs
  match skipSpace rest with
  | [] => return j
  | _ => .error "text after the value"

/-! ## Access -/

/-- The value of a field. -/
def field? (name : String) : Json → Option Json
  | .obj fields => (fields.find? (·.1 = name)).map (·.2)
  | _ => none

def bool? : Json → Option Bool
  | .bool b => some b
  | _ => none

def nat? : Json → Option Nat
  | .num (.ofNat n) => some n
  | _ => none

def int? : Json → Option Int
  | .num n => some n
  | _ => none

def str? : Json → Option String
  | .str s => some s
  | _ => none

def arr? : Json → Option (List Json)
  | .arr items => some items
  | _ => none

/-- Bytes: text when they are valid UTF-8, a list of numbers otherwise. -/
def ofBytes (b : ByteArray) : Json :=
  match String.fromUTF8? b with
  | some s => .str s
  | none => .arr (b.toList.map fun x => .num x.toNat)

def bytes? : Json → Option ByteArray
  | .str s => some s.toUTF8
  | .arr items => do
    let ns ← items.mapM fun j => do
      let n ← j.nat?
      if n < 256 then return UInt8.ofNat n else none
    return ⟨ns.toArray⟩
  | _ => none

/-! ## Bytes in hexadecimal digits, as test vectors have them -/

/-- Pairs of hexadecimal digits, as bytes. -/
def readHex : List Char → ByteArray → Option ByteArray
  | [], bytes => some bytes
  | [_], _ => none
  | a :: b :: cs, bytes => do
    let a ← hexValue? a
    let b ← hexValue? b
    readHex cs (bytes.push (UInt8.ofNat (a * 16 + b)))

/-- The bytes that a string of hexadecimal digits stands for. -/
def hex? : Json → Option ByteArray
  | .str s => readHex s.toList .empty
  | _ => none

/-- Bytes as a string of hexadecimal digits. -/
def ofHex (b : ByteArray) : Json :=
  .str (String.ofList (b.toList.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)]))

/-! ## Fields -/

/-- The value of a field, by a function such as `str?`; what is wrong names the field. -/
def get {α : Type} (name : String) (as : Json → Option α) (j : Json) : Except String α :=
  match j.field? name with
  | none => .error s!"no `{name}`"
  | some v => match as v with
    | some a => .ok a
    | none => .error s!"`{name}` is not what it should be"

/-- The value of a field that can be left out, which then stands for `other`. One that is there has to be right. -/
def getD {α : Type} (name : String) (as : Json → Option α) (other : α) (j : Json) : Except String α :=
  match j.field? name with
  | none => .ok other
  | some _ => j.get name as

/-- An object that has no other fields than these, and none of them twice: one that nobody reads would say something in vain. -/
def only (names : List String) : Json → Except String Unit
  | .obj fields => match fields.find? fun field => !names.any (· = field.1) with
    | some (name, _) => .error s!"`{name}` is not known"
    | none => match names.find? fun name => 1 < fields.countP (·.1 = name) with
      | some name => .error s!"`{name}` is there twice"
      | none => .ok ()
  | _ => .error "not an object"

end Json
end Protocol
