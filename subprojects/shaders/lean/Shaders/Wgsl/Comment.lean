import Shaders.Wgsl.Gen.Names
import Shaders.Wgsl.Profile

/-!
# Characters between tokens

Blankspace, line breaks and comments (WGSL §3.2, §3.3). The first step of parsing (§3.1) replaces every comment by a space. Here it is as
many spaces as the comment has characters, which means the same, for tokens and template lists ignore how many there are, and so every
other character keeps its place.
-/

namespace Shaders.Wgsl

/-- §3.2: “Blankspace is any combination of one or more of code points from the Unicode Pattern_White_Space property. The following is the set
of code points in Pattern_White_Space:” -/
def isBlank (c : Char) : Bool := Gen.blankspace.contains c

/-- Whether a line break begins with a character. §3.2: “a line break is any of: line feed (U+000A), vertical tab (U+000B), form feed
(U+000C), carriage return (U+000D) when not also followed by line feed (U+000A), carriage return (U+000D) followed by line feed (U+000A),
next line (U+0085), line separator (U+2028), paragraph separator (U+2029)” -/
def isLineBreak (c : Char) : Bool :=
  ['\n', '\u000b', '\u000c', '\r', '\u0085', '\u2028', '\u2029'].contains c

/-- What follows a line-ending comment, with its length, when `count` characters of it have been read. §3.3: “A line-ending comment is a kind of
comment consisting of the two code points // (U+002F followed by U+002F) and the code points that follow, up until but not including: the
next line break, or the end of the program.” -/
def skipLine (count : Nat) : List Char → Nat × List Char
  | [] => (count, [])
  | c :: rest => if isLineBreak c then (count, c :: rest) else skipLine (count + 1) rest

/-- What follows a block comment, with its length, or none if it has no end, when `count` characters of it have been read. §3.3: “A block
comment is a kind of comment consisting of: The two code points /* (U+002F followed by U+002A). Then any sequence of: A block comment, or Text
that does not contain either */ (U+002A followed by U+002F) or /* (U+002F followed by U+002A). Then the two code points */ (U+002A followed
by U+002F).” `depth` comments are open around this one.

Reading: two texts of that sequence do not stand side by side, or the rule would say nothing of what is in them. But a `/` before `*/` can be a text, and
it can begin another comment with the `*`; `opensEvery` says that it does. -/
def skipBlock (opensEvery : Bool) (depth count : Nat) : List Char → Option (Nat × List Char)
  | '*' :: '/' :: rest => match depth with
    | 0 => some (count + 2, rest)
    | depth + 1 => skipBlock opensEvery depth (count + 2) rest
  | '/' :: '*' :: rest =>
    if opensEvery ∨ rest.head? ≠ some '/' then skipBlock opensEvery (depth + 1) (count + 2) rest
    else skipBlock opensEvery depth (count + 1) ('*' :: rest)
  | _ :: rest => skipBlock opensEvery depth (count + 1) rest
  | [] => none
termination_by text => text.length

theorem skipLine_length (count : Nat) (text : List Char) :
    count ≤ (skipLine count text).1 ∧ (skipLine count text).1 + (skipLine count text).2.length = count + text.length := by
  induction text generalizing count with
  | nil => exact ⟨Nat.le_refl _, rfl⟩
  | cons c text ih =>
    simp only [skipLine]
    split
    · exact ⟨Nat.le_refl _, rfl⟩
    · have := ih (count + 1)
      simp only [List.length_cons]
      omega

theorem skipBlock_length {opensEvery : Bool} {depth count n : Nat} {text rest : List Char}
    (h : skipBlock opensEvery depth count text = some (n, rest)) : count ≤ n ∧ n + rest.length = count + text.length := by
  fun_induction skipBlock opensEvery depth count text with
  | case1 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.length_cons]
    omega
  | case2 | case3 | case4 | case5 => rename_i ih; have := ih h; simp only [List.length_cons] at this ⊢; omega
  | case6 => cases h

/-- What follows the block comment that begins with the two characters before a text. Of several comments that begin at one place it is the one in which
every `/*` begins another one, and if that has no end the shortest: §3.3 does not say which. With the profile of a browser it is always the first of
these, or none (`docs/spec-issues/wgsl-nested-comments.md`). -/
def blockComment (profile : Profile) (text : List Char) : Option (Nat × List Char) :=
  match skipBlock true 0 2 text with
  | some found => some found
  | none => if profile.opensEveryComment then none else skipBlock false 0 2 text

theorem blockComment_length {profile : Profile} {n : Nat} {text rest : List Char} (h : blockComment profile text = some (n, rest)) :
    2 ≤ n ∧ n + rest.length = 2 + text.length := by
  unfold blockComment at h
  split at h
  · rename_i found
    cases h
    exact skipBlock_length found
  · split at h
    · cases h
    · exact skipBlock_length h

theorem skipLine_slashes (count : Nat) (text : List Char) : (skipLine count text).2.count '/' ≤ text.count '/' := by
  induction text generalizing count with
  | nil => exact Nat.le_refl _
  | cons c text ih =>
    simp only [skipLine]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih (count + 1)) (List.count_le_count_cons ..)

theorem skipBlock_slashes {opensEvery : Bool} {depth count n : Nat} {text rest : List Char} (h : skipBlock opensEvery depth count text = some (n, rest)) :
    rest.count '/' ≤ text.count '/' := by
  fun_induction skipBlock opensEvery depth count text with
  | case1 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp only [List.count_cons]
    omega
  | case2 | case3 | case4 | case5 => rename_i ih; have := ih h; simp only [List.count_cons] at this ⊢; omega
  | case6 => cases h

theorem blockComment_slashes {profile : Profile} {n : Nat} {text rest : List Char} (h : blockComment profile text = some (n, rest)) :
    rest.count '/' ≤ text.count '/' := by
  unfold blockComment at h
  split at h
  · rename_i found
    cases h
    exact skipBlock_slashes found
  · split at h
    · cases h
    · exact skipBlock_slashes h

/-- So many spaces before a text. -/
def blanks (n : Nat) (text : List Char) : List Char := List.replicate n ' ' ++ text

private theorem slashes_of_blanks (n : Nat) (text : List Char) : (blanks n text).count '/' = text.count '/' := by
  rw [blanks, List.count_append, List.count_replicate]
  exact Nat.zero_add _

private theorem length_of_blanks (n : Nat) (text : List Char) : (blanks n text).length = n + text.length := by
  rw [blanks, List.length_append, List.length_replicate]

private theorem slashes_before_star (text : List Char) : ('/' :: '*' :: text).count '/' = text.count '/' + 1 := by simp

private theorem slashes_of_two (text : List Char) : ('/' :: '/' :: text).count '/' = text.count '/' + 2 := by simp

/-- Go on with a text whose first characters are done, the last one first. `passed` says that there is a `/*` without an end among them. What is replaced
behind it can be what kept it from having one, as in `/* // /*` with a `*/` on the next line, and then the search for the first comment begins anew;
otherwise there is none before what was replaced. -/
def withoutComments (profile : Profile) (passed : Bool) (done : List Char) : List Char → Except Nat (List Char)
  | '/' :: '/' :: rest =>
    if passed then withoutComments profile false [] (done.reverseAux (blanks (skipLine 2 rest).1 (skipLine 2 rest).2))
    else withoutComments profile false (blanks (skipLine 2 rest).1 done) (skipLine 2 rest).2
  | '/' :: '*' :: rest =>
    match _h : blockComment profile rest with
    | some (n, rest) =>
      if passed then withoutComments profile false [] (done.reverseAux (blanks n rest)) else withoutComments profile false (blanks n done) rest
    | none => if profile.opensEveryComment then .error done.length else withoutComments profile true ('/' :: done) ('*' :: rest)
  | c :: rest => withoutComments profile passed (c :: done) rest
  | [] => .ok done.reverse
termination_by text => (done.count '/' + text.count '/', text.length)
decreasing_by
  · have := skipLine_slashes 2 rest
    refine Prod.Lex.left _ _ ?_
    simp only [List.reverseAux_eq, List.count_nil, List.count_append, List.count_reverse, slashes_of_blanks, slashes_of_two]
    omega
  · have := skipLine_slashes 2 rest
    refine Prod.Lex.left _ _ ?_
    simp only [slashes_of_blanks, slashes_of_two]
    omega
  · have := blockComment_slashes _h
    refine Prod.Lex.left _ _ ?_
    simp only [List.reverseAux_eq, List.count_nil, List.count_append, List.count_reverse, slashes_of_blanks, slashes_before_star]
    omega
  · have := blockComment_slashes _h
    refine Prod.Lex.left _ _ ?_
    simp only [slashes_of_blanks, slashes_before_star]
    omega
  all_goals
    refine Prod.Lex.right' _ (Nat.le_of_eq ?_) (by simp only [List.length_cons]; omega)
    simp only [List.count_cons]
    omega

/-- §3.1: “Remove comments: Replace the first comment with a space code point (U+0020). Repeat until no comments remain.” What begins like
a block comment and has no end is none; with the profile of a browser that is an error, and its place is what this gives. -/
def removeComments (profile : Profile) (text : List Char) : Except Nat (List Char) := withoutComments profile false [] text

theorem withoutComments_length {profile : Profile} {passed : Bool} {done text out : List Char} (h : withoutComments profile passed done text = .ok out) :
    out.length = done.length + text.length := by
  fun_induction withoutComments profile passed done text with
  | case1 _ rest ih | case2 _ _ rest _ ih =>
    have := skipLine_length 2 rest
    have := ih h
    simp only [List.reverseAux_eq, List.length_append, length_of_blanks, List.length_cons, List.length_reverse, List.length_nil] at this ⊢
    omega
  | case3 _ _ _ _ found ih | case4 _ _ _ _ _ found _ ih =>
    have := blockComment_length found
    have := ih h
    simp only [List.reverseAux_eq, List.length_append, length_of_blanks, List.length_cons, List.length_reverse, List.length_nil] at this ⊢
    omega
  | case5 => cases h
  | case6 | case7 => rename_i ih; have := ih h; simp only [List.length_cons] at this ⊢; omega
  | case8 => cases h; simp

/-- Without its comments a text is as long as before: every other character is where it was. -/
theorem removeComments_length {profile : Profile} {text out : List Char} (h : removeComments profile text = .ok out) :
    out.length = text.length := by
  simpa using withoutComments_length h

/-- The number of the line that a place is in, and of its character in that line, from 1. §3.2: “Diagnostics that report source text
locations in terms of line numbers should use line breaks to count lines.” -/
def lineOf (text : List Char) (place : Nat) : Nat × Nat := go 1 1 place text
where
  go (line column : Nat) : Nat → List Char → Nat × Nat
  | 0, _ | _, [] => (line, column)
  | n + 1, '\r' :: '\n' :: rest => match n with
    | 0 => (line, column + 1)
    | n + 1 => go (line + 1) 1 n ('\n' :: rest).tail
  | n + 1, c :: rest => if isLineBreak c then go (line + 1) 1 n rest else go line (column + 1) n rest

end Shaders.Wgsl
