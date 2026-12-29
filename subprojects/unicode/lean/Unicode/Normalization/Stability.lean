import Unicode.Normalization.Forms

/-!
# The results of an older version (UAX #15 §3, §11)

Since Unicode 4.1 "the results of normalizing a string on one version will always be the same as normalizing it on any other
version, as long as the string contains only assigned characters according to both versions" (§3). For versions before that, §11.3
says how a later one gives what the older one gave: `normalizeAsIn`. That is for 3.1 and later: "This guarantee has been in place
for Unicode 3.1 and after."
-/

namespace Unicode

/-- The first two numbers of a version: "3.2.0" and "3.2" are `(3, 2)`. What has no number is no version. -/
def versionOf (name : String) : Option (Nat × Nat) :=
  let number (digits : List Char) : Option Nat :=
    if digits.isEmpty || !digits.all Char.isDigit then none
    else some (digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  let rest (text : List Char) : List Char := (text.dropWhile (· != '.')).drop 1
  let text := name.toList
  match number (text.takeWhile (· != '.')), number ((rest text).takeWhile (· != '.')) with
  | some major, some minor => some (major, minor)
  | _, _ => none

/-- Whether one version is before another one. -/
def isEarlier (a b : Nat × Nat) : Bool := Nat.blt a.1 b.1 || (Nat.beq a.1 b.1 && Nat.blt a.2 b.2)

namespace Database

variable (db : Database)

/-- "The Derived_Age property in the Unicode Character Database can be used to determine whether a code point is assigned for any
particular version of the standard." -/
def isAssignedIn (version : Nat × Nat) (c : Nat) : Bool :=
  match (Named.names (db.age c)).head?.bind versionOf with
  | some age => !isEarlier version age
  | none => false

/-- Step 1: "Premap a maximum of seven (rare) characters according to whatever corrigenda came between the two versions". The six
of Corrigenda #3 and #4 are in the file; the one of Corrigendum #2, U+FB1D, was corrected before 3.1. -/
def premap (version : Nat × Nat) (c : Nat) : List Nat :=
  let isBetween (own : NormalizationCorrection) : Bool := (versionOf own.version).any (isEarlier version)
  match db.corrections.find? fun own => own.point = c && isBetween own with
  | some own => own.original
  | none => [c]

/-- Step 3, for a text in a composed form: "Reorder the sequences listed in Table 10 of Section 11.5, Corrigendum 5 Sequences",
which are a first character, "One or more characters with a non-zero Canonical Combining Class property value" and a last
character, so that the last one follows the first one, and "Replace the first_character and last_character sequence with the
canonically equivalent composed character, according to the Canonical Composition Algorithm." `between` has what is between them,
the last one first. -/
def composeOver (first : Nat) (between : List Nat) : (rest : List Nat) → List Nat
  | [] => first :: between.reverse
  | c :: rest => match db.isStarter c, between, db.composite? first c with
    | false, _, _ => composeOver first (c :: between) rest
    | true, _ :: _, some p => composeOver p between rest
    | true, _, _ => first :: (between.reverse ++ composeOver c [] rest)

/-- What an older version makes of a text that has only its characters. `isByLetter` is whether that is an implementation "that
followed the letter of the specification prior to version 4.1": "Step 3 can be omitted when interoperating with implementations
that behaved as if Corrigendum #5 had already been applied." -/
def normalizePiece (version : Nat × Nat) (isByLetter : Bool) (form : Form) (text : List Nat) : List Nat :=
  let result := db.normalize form (text.flatMap (db.premap version))
  match result, isByLetter && form.isComposed && isEarlier version (4, 1) with
  | first :: rest, true => db.composeOver first [] rest
  | result, _ => result

/-- The form that an older version gives a text (§11.3), from 3.1 on. Step 2: "Handle any code points that were not defined in the
earlier version as if they were unassigned: such code points will not decompose or compose, and their Canonical_Combining_Class
value will be zero." So each stays, and what is before it has nothing to do with what follows it. `piece` has what was read since
the last one, the last character first. -/
def normalizeAsIn (version : Nat × Nat) (form : Form) (text : List Nat) (isByLetter : Bool := false) : List Nat :=
  go [] text
where
  go (piece : List Nat) : (rest : List Nat) → List Nat
    | [] => db.normalizePiece version isByLetter form piece.reverse
    | c :: rest => match db.isAssignedIn version c with
      | true => go (c :: piece) rest
      | false => db.normalizePiece version isByLetter form piece.reverse ++ c :: go [] rest

end Database

end Unicode
