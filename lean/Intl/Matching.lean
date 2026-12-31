/-!
# Matching of language tags

RFC 4647: whether a tag such as `de-Latn-DE` is one that somebody asked for by a range such as `de-*-DE`, and which of several tags is the best one. `:lang()` of CSS filters by it, and the locale matcher
`lookup` of ECMA-402 looks up as it says.

Subtags are strings of ASCII here, and a tag or a range is the list of them. Case has no meaning in either.
-/

namespace Intl.Matching

/-- A language tag, or a language range, by its subtags. -/
abbrev Subtags := List String

/-- The subtags between hyphens (§3.3.2, step 1). -/
def subtags (s : String) : Subtags := s.splitOn "-"

/-- §2: case means nothing in a tag or in a range. -/
def sameSubtag (a b : String) : Bool := a.toLower == b.toLower

def isAlphanumeric (s : String) : Bool := s.toList.all Char.isAlphanum

/-- §2.1, `language-range`: a first subtag of one to eight letters and others of one to eight letters or digits, or `*` alone. -/
def isBasicRange (r : Subtags) : Bool :=
  let fits (s : String) : Bool := 1 ≤ s.length && s.length ≤ 8
  r == ["*"] || match r with
    | first :: rest => fits first && first.toList.all Char.isAlpha && rest.all fun s => fits s && isAlphanumeric s
    | [] => false

/-- §2.2, `extended-language-range`: the same, where each subtag can be `*`. -/
def isExtendedRange (r : Subtags) : Bool :=
  let fits (s : String) : Bool := 1 ≤ s.length && s.length ≤ 8
  match r with
  | first :: rest => (first == "*" || (fits first && first.toList.all Char.isAlpha)) && rest.all fun s => s == "*" || (fits s && isAlphanumeric s)
  | [] => false

/-- §3.2: an extended range as a basic one: `*` when it begins with that, and otherwise without its wildcards. -/
def toBasic (r : Subtags) : Subtags := match r with
  | "*" :: _ => ["*"]
  | r => r.filter (· != "*")

/-! ## Filtering (§3.3) -/

/-- Is a list of subtags at the beginning of another one? -/
def isPrefix : (range tag : Subtags) → Bool
  | [], _ => true
  | _, [] => false
  | r :: range, t :: tag => sameSubtag r t && isPrefix range tag

/-- §3.3.1: a basic range matches a tag that begins with all of its subtags, and `*` matches every tag. -/
def matchesBasic (range tag : Subtags) : Bool := range == ["*"] || isPrefix range tag

/-- §3.3.2, step 3: what is left of the range is found in what is left of the tag, in its order. A subtag of the tag that is not asked for is passed over unless it is a single character, behind which is another
part of the tag. -/
def matchesRest : (range tag : Subtags) → Bool
  | [], _ => true
  | r :: range, tag =>
    if r == "*" then matchesRest range tag
    else match tag with
      | [] => false
      | t :: tag => if sameSubtag r t then matchesRest range tag else if t.length == 1 then false else matchesRest (r :: range) tag
termination_by range tag => (range.length, tag.length)

/-- §3.3.2: an extended range matches a tag whose first subtag is its first one, or any when that is `*`, and that has the others in their order. -/
def matchesExtended (range tag : Subtags) : Bool := match range, tag with
  | r :: range, t :: tag => (r == "*" || sameSubtag r t) && matchesRest range tag
  | _, _ => false

/-- §3.3: the tags that a list of ranges matches, in the order of the ranges and each once. `matches_` is one of the two ways. -/
def filterTags (matches_ : (range tag : Subtags) → Bool) (ranges tags : List Subtags) : List Subtags :=
  (ranges.flatMap fun range => tags.filter (matches_ range)).eraseDups

/-! ## Lookup (§3.4) -/

/-- A range without its last subtag, and without a single letter or digit that stands before that. -/
def truncated (range : Subtags) : Subtags :=
  let shorter := range.dropLast
  if shorter.getLast?.any (·.length == 1) then shorter.dropLast else shorter

theorem truncated_lt {range : Subtags} (h : range ≠ []) : (truncated range).length < range.length := by
  have hp : 0 < range.length := List.length_pos_iff.mpr h
  unfold truncated
  simp only
  split <;> simp only [List.length_dropLast] <;> omega

/-- The tag that a range finds: itself, or the first one that is left when it is made shorter from the end. -/
def lookupRange (tags : List Subtags) (range : Subtags) : Option Subtags :=
  if _h : range = [] then none
  else match tags.find? fun tag => tag.length == range.length && isPrefix range tag with
    | some tag => some tag
    | none => lookupRange tags (truncated range)
termination_by range.length
decreasing_by exact truncated_lt _h

/-- §3.4: the tag for a list of ranges: that of the first range that has one. `*` says nothing here, so it is passed over, and without a tag for any of them there is a default, which is the
caller's. An extended range counts as the basic one that it stands for. -/
def lookup (tags ranges : List Subtags) (default_ : Option Subtags := none) : Option Subtags :=
  ((ranges.map toBasic).filter (· != ["*"])).findSome? (lookupRange tags) <|> default_

/-! ## Laws -/

/-- A tag that begins with the subtags of a range without wildcards has all of them in their order. -/
theorem matchesRest_of_isPrefix : ∀ {range tag : Subtags}, "*" ∉ range → isPrefix range tag = true → matchesRest range tag = true
  | [], _, _, _ => by simp [matchesRest]
  | _ :: _, [], _, h => by simp [isPrefix] at h
  | r :: range, t :: tag, hr, h => by
    simp only [isPrefix, Bool.and_eq_true] at h
    have hr' : r ≠ "*" := fun e => hr (by simp [e])
    unfold matchesRest
    simp [hr', h.1, matchesRest_of_isPrefix (fun e => hr (List.mem_cons_of_mem _ e)) h.2]

/-- spec 017 FR10 (RFC 4647 §3.3.2): what basic filtering finds for a range, extended filtering finds, too. -/
theorem matchesExtended_of_basic {range tag : Subtags} (hr : "*" ∉ range) (hn : range ≠ []) (h : matchesBasic range tag = true) :
    matchesExtended range tag = true := by
  match range, tag, h with
  | [], _, _ => exact absurd rfl hn
  | r :: range, [], h =>
    have : r ≠ "*" := fun e => hr (by simp [e])
    simp [matchesBasic, isPrefix, this] at h
  | r :: range, t :: tag, h =>
    have hr' : r ≠ "*" := fun e => hr (by simp [e])
    have h : isPrefix (r :: range) (t :: tag) = true := by simpa [matchesBasic, hr'] using h
    simp only [isPrefix, Bool.and_eq_true] at h
    simp [matchesExtended, h.1, matchesRest_of_isPrefix (fun e => hr (List.mem_cons_of_mem _ e)) h.2]

theorem lookupRange_mem (tags : List Subtags) (range : Subtags) {tag : Subtags} (h : lookupRange tags range = some tag) : tag ∈ tags := by
  induction hn : range.length using Nat.strongRecOn generalizing range with
  | _ n ih =>
    unfold lookupRange at h
    split at h
    · cases h
    · rename_i hne
      split at h
      · rename_i found hf
        cases h
        exact List.mem_of_find?_eq_some hf
      · exact ih _ (hn ▸ truncated_lt hne) _ h rfl

/-- spec 017 FR10 (RFC 4647 §3.4): what a lookup finds is one of the tags, or the default. -/
theorem lookup_mem {tags ranges : List Subtags} {default_ : Option Subtags} {tag : Subtags} (h : lookup tags ranges default_ = some tag) :
    tag ∈ tags ∨ default_ = some tag := by
  unfold lookup at h
  cases hf : ((ranges.map toBasic).filter (· != ["*"])).findSome? (lookupRange tags) with
  | none => rw [hf] at h; exact .inr h
  | some found =>
    rw [hf] at h
    cases h
    obtain ⟨range, _, hr⟩ := List.exists_of_findSome?_eq_some hf
    exact .inl (lookupRange_mem tags range hr)

end Intl.Matching
