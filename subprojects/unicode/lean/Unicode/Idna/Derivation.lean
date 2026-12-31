import Unicode.Idna.Processing

/-!
# Where the table for domain names comes from (UTS #46 §6)

`IdnaMappingTable.txt` is what holds (§5), and `Database.idnaStatus` and `idnaMapping` have it. Here is how it is made of other properties: `derived` is the row of a code point by the steps of §6, and
`unicode/idna` compares it with the table for every code point of every version. So whoever has a version of Unicode that has no table yet can make it.
-/

namespace Unicode.Idna

variable (db : Database)

/-- The characters that part labels (§2.3): the full stop and three that become one. -/
def isSeparator (c : Nat) : Bool := [0x2E, 0xFF0E, 0x3002, 0xFF61].contains c

/-- Step 1: the base mapping. The controls for bidirectional text stay, so that step 6 refuses them, and the capital sharp s becomes the small one. -/
def baseMapping (c : Nat) : List Nat :=
  if isSeparator c then [0x2E] else if db.isBidiControl c then [c] else if c = 0x1E9E then [0xDF] else db.nfkcCasefold c

/-- Step 2, table 3: the base valid set. ASCII is in it but for the full stop. -/
def isInBaseValidSet (c : Nat) : Bool :=
  if isAscii c then c != 0x2E else
    (c == 0xDF || db.nfkcCasefold c == [c]) && ![.Cc, .Cf, .Cn, .Co, .Cs, .Zl, .Zp, .Zs].contains (db.generalCategory c) &&
      !(db.isIdsUnaryOperator c || db.isIdsBinaryOperator c || db.isIdsTrinaryOperator c)

/-- Step 3: the base exclusion set, two replacement characters and the tags. -/
def isInBaseExclusionSet (c : Nat) : Bool := c == 0xFFFC || c == 0xFFFD || (Nat.ble 0xE0001 c && Nat.ble c 0xE007F)

/-- Step 4: the deviation set, the joiners, the sharp s and the final sigma. -/
def isInDeviationSet (c : Nat) : Bool := [0x200C, 0x200D, 0xDF, 0x3C2].contains c

/-- Step 6: the status of a code point, and its mapping. (Step 5 keeps what a later version of Unicode would change, and has nothing yet.) -/
def firstRow (c : Nat) : IdnaStatus × Option (List Nat) :=
  let mapped := baseMapping db c
  if isInDeviationSet c then (.deviation, some mapped)
  else if isInBaseExclusionSet c || db.generalCategory c == .Cn then (.disallowed, none)
  else if !isSeparator c && !mapped.all (isInBaseValidSet db) then (.disallowed, none)
  else if mapped.isEmpty then (.ignored, none)
  else if mapped == [c] then (.valid, none)
  else (.mapped, some mapped)

/-- Whether a mapping may have a code point: one that is valid or a deviation. -/
def isKept (c : Nat) : Bool := match (firstRow db c).1 with
  | .valid | .deviation => true
  | _ => false

/-- Step 7: a character whose mapping has one that is neither valid nor a deviation is disallowed. The text repeats that until nothing changes. Once is enough, for the step makes no character valid and
no deviation, and takes none away (`derived_keeps`). -/
def derived (c : Nat) : IdnaStatus × Option (List Nat) := match firstRow db c with
  | (.mapped, some mapped) => if mapped.all (isKept db) then (.mapped, some mapped) else (.disallowed, none)
  | row => row

/-- What step 7 asks of a character is the same after it. -/
theorem derived_keeps (c : Nat) : ((derived db c).1 = .valid ∨ (derived db c).1 = .deviation) ↔ isKept db c = true := by
  unfold derived isKept
  split
  · next h => rw [h]; dsimp only; split <;> simp
  · cases (firstRow db c).1 <;> simp

end Unicode.Idna
