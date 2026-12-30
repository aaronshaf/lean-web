import Ecma.Machine.Bind

/-!
# Answers that are known without the steps

Some algorithms are asked the same thing again and again, and take many steps to say it. For each of these a function here has the answer, for the
arguments that it knows of. A call asks it first (`Ecma.Machine.enter`), and goes through the steps of the text when it has none.

What such a function answers is what the steps return, for all arguments. The theorems about that run the steps of the text alone
(`Program.plain`): `EcmaEngine.NameCorrect.name_is_the_steps`.
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-! ## The name that an identifier is

StringValue of an |IdentifierName| (§13.1.2): "the String value whose code units are the UTF-16 encoding of the code points" that IdentifierCodePoints
(§12.7.1.2) gives. A name can have escapes in it: `\u0061` and `\u{61}` are `a`. -/

/-- The alternatives of |HexDigit|, each with its MV (§12.9.3.1). -/
def digits : List (Name × Nat) :=
  [(n%"HexDigit.1", 0), (n%"HexDigit.2", 1), (n%"HexDigit.3", 2), (n%"HexDigit.4", 3), (n%"HexDigit.5", 4), (n%"HexDigit.6", 5),
    (n%"HexDigit.7", 6), (n%"HexDigit.8", 7), (n%"HexDigit.9", 8), (n%"HexDigit.10", 9), (n%"HexDigit.11", 10), (n%"HexDigit.12", 11),
    (n%"HexDigit.13", 12), (n%"HexDigit.14", 13), (n%"HexDigit.15", 14), (n%"HexDigit.16", 15), (n%"HexDigit.17", 10), (n%"HexDigit.18", 11),
    (n%"HexDigit.19", 12), (n%"HexDigit.20", 13), (n%"HexDigit.21", 14), (n%"HexDigit.22", 15)]

/-- MV of a |HexDigit| (§12.9.3.1). -/
def digitOf : ParseNode → Option Nat
  | .node _ alt .. => find? alt digits
  | _ => none

/-- MV of |HexDigits| or |CodePoint| (§12.9.3.1), when the digits behind it are worth `rest`, and `unit` is what one more in front of them counts. The last
digit is the outermost: `\u{61}` has the 1 beside the |HexDigits| that is the 6. -/
def hexOnto : (unit rest : Nat) → ParseNode → Option Nat
  | unit, rest, .node _ alt _ _ _ _ [k] _ => match Nat.beq alt n%"CodePoint.1" with
    | true => hexOnto unit rest k
    | false => match Nat.beq alt n%"HexDigits.1", digitOf k with
      | true, some d => some (d * unit + rest)
      | _, _ => none
  | unit, rest, .node _ alt _ _ _ _ [k, d] _ => match Nat.beq alt n%"HexDigits.2", digitOf d with
    | true, some d => hexOnto (unit * 16) (d * unit + rest) k
    | _, _ => none
  | _, _, _ => none

/-- MV of |Hex4Digits| (§12.9.3.1). -/
def fourOf : ParseNode → Option Nat
  | .node _ alt _ _ _ _ [a, b, c, d] _ => match Nat.beq alt n%"Hex4Digits.1", digitOf a, digitOf b, digitOf c, digitOf d with
    | true, some a, some b, some c, some d => some (4096 * a + 256 * b + 16 * c + d)
    | _, _, _, _, _ => none
  | _ => none

/-- The one code point that a part of a text is, if it is one. -/
def pointAt (text : M.Str) (start stop : Nat) : Option Nat :=
  match Nat.beq stop (start + 1) with
  | true => M.strUnit text start
  | false => match Prim.codePointsOf (M.strUnits (M.strSub text start stop)) with
    | [cp] => some cp
    | _ => none

/-- IdentifierCodePoint of a |UnicodeEscapeSequence| (§12.7.1.3). -/
def escapeOf : ParseNode → Option Nat
  | .node _ alt _ _ _ _ [.term _ _, .node i a p s x y ks cs] _ => match Nat.beq alt n%"UnicodeEscapeSequence.1" with
    | true => fourOf (.node i a p s x y ks cs)
    | false => none
  | .node _ alt _ _ _ _ [.term _ _, .node i a p s x y ks cs, .term _ _] _ => match Nat.beq alt n%"UnicodeEscapeSequence.2" with
    | true => hexOnto 1 0 (.node i a p s x y ks cs)
    | false => none
  | _ => none

/-- IdentifierCodePoint of an |IdentifierStart| or |IdentifierPart| (§12.7.1.3). -/
def pointOf (text : M.Str) : ParseNode → Option Nat
  | .node _ alt _ _ _ _ [.node _ _ _ _ start stop _ _] _ => match Nat.beq alt n%"IdentifierPart.1" || Nat.beq alt n%"IdentifierStart.1" with
    | true => pointAt text start stop
    | false => none
  | .node _ alt _ _ _ _ [.term _ _, .node i a p s x y ks cs] _ => match Nat.beq alt n%"IdentifierPart.2" || Nat.beq alt n%"IdentifierStart.2" with
    | true => escapeOf (.node i a p s x y ks cs)
    | false => none
  | _ => none

/-- IdentifierCodePoints of an |IdentifierName| (§12.7.1.2), in front of `rest`. -/
def pointsOnto (text : M.Str) : (rest : List Nat) → ParseNode → Option (List Nat)
  | rest, .node _ alt _ _ _ _ [c] _ => match Nat.beq alt n%"IdentifierName.1", pointOf text c with
    | true, some cp => some (cp :: rest)
    | _, _ => none
  | rest, .node _ alt _ _ _ _ [n, c] _ => match Nat.beq alt n%"IdentifierName.2", pointOf text c with
    | true, some cp => pointsOnto text (cp :: rest) n
    | _, _ => none
  | _, _ => none

/-- The String with these code points, if they are some and a String can have so many. One that has not even room for two code units has no names here. -/
def stringOfPoints (cps : List Nat) : Option M.Str :=
  let us := Prim.encode cps
  match Nat.ble 2 M.limits.stringLength && cps.all (Nat.ble · 0x10FFFF), Prim.tooLong M us.length with
  | true, none => some (M.strOfUnits us)
  | _, _ => none

/-- StringValue of an |IdentifierName|. `tree` is the record of the text that it is in. -/
def nameOf (σ : M.Store) (tree : Ref) (n : ParseNode) : Option M.Str :=
  match M.field σ tree n%"Text" with
  | .text s => match pointsOnto s [] n with
    | some cps => stringOfPoints cps
    | none => none
  | _ => none

/-- The same, of a value. -/
def nameOfNode (σ : M.Store) : Value M → Option (Value M)
  | .node t n => match nameOf σ t n with
    | some s => some (.str s)
    | none => none
  | _ => none

/-! ## Asking -/

/-- What an algorithm with these arguments returns when the execution context stack is `cx`, if that is known, and the store after it. Without an answer
the store is as it was. -/
def Shortcut.answer (s : Shortcut) (_cx : List Ref) (args : List (Value M)) (σ : M.Store) : Option (Value M) × M.Store :=
  match s with
  -- The rule for |Identifier| has the |IdentifierName| behind its own node.
  | .identifierName => match args with
    | [n] | [_, n] => (nameOfNode σ n, σ)
    | _ => (none, σ)

end Ecma.Machine
