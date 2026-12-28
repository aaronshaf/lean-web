/-!
# JSON texts

"_jsonString_ is a valid JSON text as specified in ECMA-404" (§25.5.2.1). ECMA-404 gives the syntax as diagrams; this is
an automaton that follows them, one code point at a time, with a stack of the objects and arrays that are open.
-/

namespace Ecma.Machine.Json

/-- Where in the syntax a text is. -/
inductive State where
  /-- A value has to start. -/
  | value
  /-- After `[`: a value or `]`. -/
  | valueOrEnd
  /-- After a value. -/
  | after
  /-- After `,` in an object: a name. -/
  | name
  /-- After `{`: a name or `}`. -/
  | nameOrEnd
  /-- After a name: `:`. -/
  | colon
  /-- In a string, which is a name or a value; after `\`; and with `n` hexadecimal digits to come. -/
  | string (isName : Bool)
  | escape (isName : Bool)
  | hex (isName : Bool) (n : Nat)
  /-- In `true`, `false` or `null`: what is left of it. -/
  | literal (rest : List Nat)
  /-- In a number: after `-`, after a leading `0`, in the digits before the point, after the point, in the fraction,
  after `e`, after the sign of the exponent, and in its digits. -/
  | minus
  | zero
  | digits
  | point
  | fraction
  | exponent
  | sign
  | exponentDigits

/-- "Insignificant whitespace": tab, line feed, carriage return, space. -/
def isSpace (c : Nat) : Bool := [0x09, 0x0A, 0x0D, 0x20].any (Nat.beq c)

def isDigit (c : Nat) : Bool := Nat.ble 0x30 c && Nat.ble c 0x39

def isHexDigit (c : Nat) : Bool :=
  isDigit c || (Nat.ble 0x41 c && Nat.ble c 0x46) || (Nat.ble 0x61 c && Nat.ble c 0x66)

/-- The start of a value. `open_` has, for each object (true) or array (false) that is open, one element. -/
def startValue (open_ : List Bool) (c : Nat) : Option (State × List Bool) :=
  match c with
  | 0x7B => some (.nameOrEnd, true :: open_)
  | 0x5B => some (.valueOrEnd, false :: open_)
  | 0x22 => some (.string false, open_)
  | 0x74 => some (.literal [0x72, 0x75, 0x65], open_)
  | 0x66 => some (.literal [0x61, 0x6C, 0x73, 0x65], open_)
  | 0x6E => some (.literal [0x75, 0x6C, 0x6C], open_)
  | 0x2D => some (.minus, open_)
  | 0x30 => some (.zero, open_)
  | c => match isDigit c with
    | true => some (.digits, open_)
    | false => none

/-- What can come after a value: white space, `,`, or the end of what it is in. -/
def afterValue (open_ : List Bool) (c : Nat) : Option (State × List Bool) :=
  match isSpace c, c, open_ with
  | true, _, _ => some (.after, open_)
  | _, 0x2C, true :: _ => some (.name, open_)
  | _, 0x2C, false :: _ => some (.value, open_)
  | _, 0x7D, true :: rest => some (.after, rest)
  | _, 0x5D, false :: rest => some (.after, rest)
  | _, _, _ => none

/-- In a number, a digit goes on to `next`; what else can come is up to `other`. -/
def digitOr (next : State) (open_ : List Bool) (c : Nat) (other : Option (State × List Bool)) :
    Option (State × List Bool) :=
  match isDigit c with
  | true => some (next, open_)
  | false => other

/-- `e` or `E`, or the end of the number. -/
def exponentOrEnd (open_ : List Bool) (c : Nat) : Option (State × List Bool) :=
  match Nat.beq c 0x65 || Nat.beq c 0x45 with
  | true => some (.exponent, open_)
  | false => afterValue open_ c

/-- `.`, or what can come after a fraction. -/
def pointOrEnd (open_ : List Bool) (c : Nat) : Option (State × List Bool) :=
  match Nat.beq c 0x2E with
  | true => some (.point, open_)
  | false => exponentOrEnd open_ c

/-- White space stays in the same place; anything else has to be `f`. -/
def spaceOr (s : State) (open_ : List Bool) (c : Nat) (f : Option (State × List Bool)) : Option (State × List Bool) :=
  match isSpace c with
  | true => some (s, open_)
  | false => f

/-- The place after one more code point. -/
def step (open_ : List Bool) (c : Nat) : State → Option (State × List Bool)
  | .value => spaceOr .value open_ c (startValue open_ c)
  | .valueOrEnd => spaceOr .valueOrEnd open_ c (match Nat.beq c 0x5D with
    | true => afterValue open_ c
    | false => startValue open_ c)
  | .after => afterValue open_ c
  | .name => spaceOr .name open_ c (match Nat.beq c 0x22 with
    | true => some (.string true, open_)
    | false => none)
  | .nameOrEnd => spaceOr .nameOrEnd open_ c (match c with
    | 0x22 => some (.string true, open_)
    | 0x7D => afterValue open_ c
    | _ => none)
  | .colon => spaceOr .colon open_ c (match Nat.beq c 0x3A with
    | true => some (.value, open_)
    | false => none)
  | .string isName => match c with
    | 0x22 => some (match isName with | true => .colon | false => .after, open_)
    | 0x5C => some (.escape isName, open_)
    | c => match Nat.blt c 0x20 with
      | true => none
      | false => some (.string isName, open_)
  | .escape isName => match c with
    | 0x75 => some (.hex isName 4, open_)
    | c => match [0x22, 0x5C, 0x2F, 0x62, 0x66, 0x6E, 0x72, 0x74].any (Nat.beq c) with
      | true => some (.string isName, open_)
      | false => none
  | .hex isName n => match isHexDigit c, n with
    | true, n + 2 => some (.hex isName (n + 1), open_)
    | true, _ => some (.string isName, open_)
    | false, _ => none
  | .literal rest => match rest with
    | [] => afterValue open_ c
    | r :: rest => match Nat.beq c r with
      | true => some (.literal rest, open_)
      | false => none
  | .minus => match Nat.beq c 0x30 with
    | true => some (.zero, open_)
    | false => digitOr .digits open_ c none
  | .zero => pointOrEnd open_ c
  | .digits => digitOr .digits open_ c (pointOrEnd open_ c)
  | .point => digitOr .fraction open_ c none
  | .fraction => digitOr .fraction open_ c (exponentOrEnd open_ c)
  | .exponent => match Nat.beq c 0x2B || Nat.beq c 0x2D with
    | true => some (.sign, open_)
    | false => digitOr .exponentDigits open_ c none
  | .sign => digitOr .exponentDigits open_ c none
  | .exponentDigits => digitOr .exponentDigits open_ c (afterValue open_ c)

/-- Whether a text can end here, with nothing open. -/
def State.canEnd : State → Bool
  | .after | .zero | .digits | .fraction | .exponentDigits | .literal [] => true
  | _ => false

/-- Whether the rest of a text completes it. -/
def isText (s : State) (open_ : List Bool) : List Nat → Bool
  | [] => s.canEnd && open_.isEmpty
  | c :: cs => match step open_ c s with
    | some (s, open_) => isText s open_ cs
    | none => false

/-- Whether a sequence of code points is a JSON text: one value, with white space around it. -/
def isJsonText (text : List Nat) : Bool := isText .value [] text

end Ecma.Machine.Json
