/-!
# Punycode

RFC 3492: some code points as ASCII ones, and back. Its algorithms are Bootstring's (§6), with the parameters of §5. What the text calls a variable is an argument here, and a loop is a
function that calls itself.

The text's integers can overflow (§6.4), and it leaves their size to who uses it: 26 bits are enough for every label that a domain name can have. Here they have no size, and so the
encoder never fails. The decoder fails with a number beyond the last code point, U+10FFFF, for that is no text.
-/

namespace Unicode.Idna.Punycode

/-! ## The parameters (§5) -/

def base : Nat := 36
def tmin : Nat := 1
def tmax : Nat := 26
def skew : Nat := 38
def damp : Nat := 700
def initialBias : Nat := 72
def initialN : Nat := 0x80

/-- U+002D, which stands behind the basic code points of a text. -/
def delimiter : Nat := 0x2D

/-- The digit that a code point is, if it is one: the letters are 0 to 25 in either case, and `0` to `9` are 26 to 35. -/
def digit? (c : Nat) : Option Nat :=
  if 0x61 ≤ c ∧ c ≤ 0x7A then some (c - 0x61)
  else if 0x41 ≤ c ∧ c ≤ 0x5A then some (c - 0x41)
  else if 0x30 ≤ c ∧ c ≤ 0x39 then some (c - 0x30 + 26)
  else none

/-- The code point for a digit, a small letter or one of `0` to `9`. -/
def ofDigit (d : Nat) : Nat := if d < 26 then d + 0x61 else d - 26 + 0x30

/-! ## The bias (§6.1) -/

/-- The loop of `adapt`: divides `delta` until it is small, and gives it with `k`. Each round takes more than nothing away, so `delta` rounds are enough. -/
def adaptLoop : (rounds delta k : Nat) → Nat × Nat
  | 0, delta, k => (delta, k)
  | rounds + 1, delta, k => match Nat.blt ((base - tmin) * tmax / 2) delta with
    | true => adaptLoop rounds (delta / (base - tmin)) (k + base)
    | false => (delta, k)

/-- The bias for the next delta, by the one that was just read or written. -/
def adapt (delta points : Nat) (isFirst : Bool) : Nat :=
  let delta := if isFirst then delta / damp else delta / 2
  let delta := delta + delta / points
  match adaptLoop delta delta 0 with
  | (delta, k) => k + (base - tmin + 1) * delta / (delta + skew)

/-- The threshold of a place of a delta: `k` counts the places by `base`. -/
def threshold (k bias : Nat) : Nat := if k ≤ bias then tmin else if bias + tmax ≤ k then tmax else k - bias

/-! ## Decoding (§6.2) -/

/-- Reads one delta: gives what is added to `i`, and the rest of the input. -/
def readDelta (bias : Nat) : (input : List Nat) → (k w delta : Nat) → Option (Nat × List Nat)
  | [], _, _, _ => none
  | c :: input, k, w, delta => match digit? c with
    | none => none
    | some digit =>
      let delta := delta + digit * w
      let t := threshold k bias
      if digit < t then some (delta, input) else readDelta bias input (k + base) (w * (base - t)) delta

theorem readDelta_length {bias : Nat} : ∀ {input : List Nat} {k w delta : Nat} {found : Nat × List Nat}, readDelta bias input k w delta = some found → found.2.length < input.length
  | [], _, _, _, _, h => by cases h
  | c :: input, k, w, delta, found, h => by
    unfold readDelta at h
    split at h
    · cases h
    · simp only at h
      split at h
      · cases h; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (readDelta_length h)

/-- Puts an element at an index of a list. -/
def insertAt (i n : Nat) (output : List Nat) : List Nat := output.take i ++ n :: output.drop i

/-- The code points that the deltas say, each at its place in `output`. Each round reads one digit at least, so as many rounds as the input is long are enough (`readAll_rounds`). -/
def readAll : (rounds n i bias : Nat) → (output input : List Nat) → Option (List Nat)
  | _, _, _, _, output, [] => some output
  | 0, _, _, _, _, _ :: _ => none
  | rounds + 1, n, i, bias, output, c :: input => match readDelta bias (c :: input) base 1 0 with
    | none => none
    | some (delta, input) =>
      let points := output.length + 1
      let i' := i + delta
      let n := n + i' / points
      if 0x10FFFF < n then none else readAll rounds n (i' % points + 1) (adapt delta points (i == 0)) (insertAt (i' % points) n output) input

/-- More rounds than the input is long change nothing. -/
theorem readAll_rounds : ∀ {rounds more : Nat} {n i bias : Nat} {output input : List Nat}, input.length ≤ rounds → input.length ≤ more →
    readAll rounds n i bias output input = readAll more n i bias output input
  | rounds, more, _, _, _, _, [], _, _ => by cases rounds <;> cases more <;> rfl
  | 0, _, _, _, _, _, _ :: _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | _, 0, _, _, _, _, _ :: _, _, h => absurd h (Nat.not_succ_le_zero _)
  | rounds + 1, more + 1, n, i, bias, output, c :: input, h, h' => by
    unfold readAll
    cases hd : readDelta bias (c :: input) base 1 0 with
    | none => rfl
    | some found =>
      have := readDelta_length hd
      simp only [List.length_cons] at this h h'
      dsimp only
      split
      · rfl
      · exact readAll_rounds (by omega) (by omega)

/-- What stands before the last delimiter, and what stands behind it. Without a delimiter everything stands behind it, and with one in front of everything, too: nothing is consumed then, so
the delimiter is a digit that isn't one. -/
def parts (input : List Nat) : List Nat × List Nat :=
  let behind := (input.reverse.takeWhile (· != delimiter)).reverse
  match input.length - behind.length with
  | 0 | 1 => ([], input)
  | n + 1 => (input.take n, behind)

/-- The text that some code points stand for, or `none` when they are no Punycode. -/
def decode (input : List Nat) : Option (List Nat) :=
  let (basic, digits) := parts input
  if basic.all (· < initialN) then readAll digits.length initialN 0 initialBias basic digits else none

/-! ## Encoding (§6.3) -/

/-- The digits of a delta. Each round divides `q` by at least 10, so `q` rounds and one are enough. -/
def writeDelta (bias : Nat) : (rounds q k : Nat) → List Nat
  | 0, q, _ => [ofDigit q]
  | rounds + 1, q, k =>
    let t := threshold k bias
    if q < t then [ofDigit q] else ofDigit (t + (q - t) % (base - t)) :: writeDelta bias rounds ((q - t) / (base - t)) (k + base)

/-- What the encoder has come to: how far it is from the last code point that it wrote, the bias, how many code points are written, and the output, its last part first. -/
structure Written where
  delta : Nat
  bias : Nat
  count : Nat
  output : List (List Nat)

/-- One code point `c` of the input, while those that are `n` are written: `basics` are written already. -/
def writeOne (n basics : Nat) (w : Written) (c : Nat) : Written :=
  if c < n then { w with delta := w.delta + 1 }
  else if c = n then
    { delta := 0, bias := adapt w.delta (w.count + 1) (w.count == basics), count := w.count + 1, output := writeDelta w.bias (w.delta + 1) w.delta base :: w.output }
  else w

/-- The least element that is at least `n`. -/
def leastFrom (n : Nat) (input : List Nat) : Option Nat := (input.filter (n ≤ ·)).min?

/-- Writes the code points from `n` on, the least ones first. Each round writes one at least, so as many rounds as the input is long are enough. -/
def writeAll (basics : Nat) (input : List Nat) : (rounds n : Nat) → Written → Written
  | 0, _, w => w
  | rounds + 1, n, w => match leastFrom n input with
    | none => w
    | some m =>
      let w := input.foldl (writeOne m basics) { w with delta := w.delta + (m - n) * (w.count + 1) }
      writeAll basics input rounds (m + 1) { w with delta := w.delta + 1 }

/-- Some code points in ASCII. -/
def encode (input : List Nat) : List Nat :=
  let basic := input.filter (· < initialN)
  let w := writeAll basic.length input input.length initialN { delta := 0, bias := initialBias, count := basic.length, output := [] }
  basic ++ (if basic.isEmpty then [] else [delimiter]) ++ w.output.reverse.flatten

end Unicode.Idna.Punycode
