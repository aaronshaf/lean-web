import Pdf.Jbig2.Data

/-!
# Pages (ITU-T T.88, 7.3.1, 7.3.2 and clause 8)

A page is a picture with one value everywhere at first, and its regions are drawn on it one after the other. A region can wait in between
for another one that refines it.
-/

namespace Pdf.Jbig2

/-! ## What segments can need (7.3.1, 7.3.2) -/

/-- Whether a segment can name others of these kinds (7.3.1). -/
def canName (kind : Kind) (others : List Kind) : Bool :=
  let isWaiting (other : Kind) : Bool := match other with | .region _ .intermediate => true | _ => false
  match kind with
  | .symbols => others.all fun other => other = .symbols || other = .tables
  | .region .text _ => others.all fun other => other = .symbols || other = .tables
  | .region .halftone _ => others = [.patterns]
  | .region .refinement .intermediate => others.length = 1 && others.all isWaiting
  | .region .refinement _ => others.length ≤ 1 && others.all isWaiting
  | .extension => true
  | _ => others.isEmpty

/-- Whether a kind of segment can be on this page, or on none, which is the page 0 (7.3.2). -/
def canHavePage (kind : Kind) (page : Nat) : Bool :=
  match kind with
  | .region .. | .page | .endOfPage | .endOfStripe => page ≠ 0
  | .endOfFile => page = 0
  | _ => true

/-! ## Pages (8.2) -/

/-- A segment that was there. -/
structure Entry where
  kind : Kind
  page : Nat
  result : Option Result
  /-- The segments that it names. -/
  others : List Nat
  /-- Whether nothing behind it may name it any more (7.2.4). -/
  isOver : Bool
  /-- Whether only the extensions right behind it may (7.2.3). -/
  isDeferred : Bool
deriving Inhabited

/-- What an extension is about (7.4.15.1): the segments that it names, or without any its page, or the whole stream where it is on none. -/
inductive About where
  | stream
  | page
  | segments (others : List Nat)
deriving Repr, DecidableEq, Inhabited

def About.of (page : Nat) (others : List Nat) : About :=
  if !others.isEmpty then .segments others else if page = 0 then .stream else .page

/-- What is known behind some segments of a page and of those that are on none. -/
structure Known where
  /-- The segments by their numbers, the last one in front. They all stay, for whoever says that nobody needs one any more can be wrong. -/
  segments : List (Nat × Entry) := []
  info : Option PageInfo := none
  picture : Bitmap := default
  /-- How many rows the stripes have that are done, how far down regions went, and whether one came behind the last stripe. -/
  done : Nat := 0
  lowest : Nat := 0
  isOpen : Bool := false
  isOver : Bool := false
  remarks : List (About × Extension) := []
  /-- The profiles of the whole stream, and those of the page. -/
  profiles : Option (List Nat) := none
  own : Option (List Nat) := none
  /-- How many pixels and other things may still come. -/
  left : Nat
  faults : List Fault := []
deriving Inhabited

/-- What a page says about its regions, and one that doesn't keep to it (7.4.8.5): that there are refinements, that regions wait, and that
some have another operator than the page. A refinement of the page itself replaces it. -/
def PageInfo.allows (page : PageInfo) (content : Content) (use : Use) (names : Bool) (info : Info) : Bool :=
  let isOfPage := content = .refinement && !names
  (page.hasRefinements || content ≠ .refinement) && (page.needsBuffers || use ≠ .intermediate) &&
    (isOfPage || page.isOverridden || info.operator = page.operator)

/-- Whether two pictures of one width have the same in some rows. -/
def Bitmap.hasSame (a b : Bitmap) (first last : Nat) : Bool :=
  a.pixels.extract (first * a.width) (last * a.width) == b.pixels.extract (first * a.width) (last * a.width)

/-- The picture of a page behind a region that is drawn on it (8.2, steps 5 a, 5 c and 5 d). A page that doesn't say how high it is grows
with its regions, by the rows that they have. Nothing may change in a stripe that is done (7.4.10). -/
def Known.draw (known : Known) (about : PageInfo) (info : Info) (own : Bitmap) (place : Nat) : Except Stop Known := do
  let height := if about.height.isNone then max known.picture.height (info.y + own.height) else known.picture.height
  let more := about.width * (height - known.picture.height)
  if known.left < more then throw (.limit "decoded data")
  let before := known.picture.grow height about.pixel
  let picture := before.draw own info.x info.y info.operator
  let faults := if picture.hasSame before info.y known.done then known.faults else ⟨place, .jbig2 "7.4.10"⟩ :: known.faults
  return { known with
    picture, faults, isOpen := true, left := known.left - more, lowest := max known.lowest (min (info.y + own.height) height) }

/-- A stripe that is done, with its last row (7.4.10): below the one before it, in the page, and no higher than the page says (7.4.8.6).
Nothing is drawn below it yet. -/
def Known.endStripe (known : Known) (about : PageInfo) (last place : Nat) : Known :=
  let isIn := known.done ≤ last && !about.height.any (· ≤ last) && about.stripe.any (last + 1 - known.done ≤ ·)
  let below := known.picture.pixels.extract ((last + 1) * about.width) (known.lowest * about.width)
  let isRight := isIn && below.toList.all (· = about.pixel)
  { known with
    done := max known.done (last + 1), isOpen := false
    faults := if isRight then known.faults else ⟨place, .jbig2 "7.4.10"⟩ :: known.faults }

/-- What a segment does (7.4.2.2 to 7.4.12, and 8.2, step 5). -/
def step (known : Known) (segment : Segment) : Except Stop Known := do
  let { header, first, stop, data, faults } := segment
  let { number, kind, page, others, isRetained, isDeferred, length } := header
  let refuse {α : Type} (part : String) : Except Stop α := .error (.wrong ⟨first, .jbig2 part⟩)
  let note (known : Known) (part : String) (isWrong : Bool) : Known :=
    if isWrong then { known with faults := ⟨first, .jbig2 part⟩ :: known.faults } else known
  if !canHavePage kind page then refuse "7.3.2"
  if (known.segments.lookup number).isSome then refuse "7.2.2"
  -- What it names is there, on its own page or on none, and an earlier one hasn't said that nothing needs it any more.
  let named ← others.mapM fun (other, _) => match known.segments.lookup other with
    | some own => if own.page = 0 || own.page = page then return own else refuse "7.3.2"
    | none => refuse "7.2.5"
  let known := { known with faults := faults ++ known.faults }
  let known := note known "7.2.4" (named.any (·.isOver))
  -- What only extensions need stands right in front of them, or of others that are about it alone (7.2.3).
  let isRightBehind (other : Nat) : Bool := kind = .extension && others.length = 1 &&
    (known.segments.takeWhile (·.1 ≠ other)).all fun (_, own) => own.kind = .extension && own.others = [other]
  let isDeferring (other : Nat) : Bool := (known.segments.lookup other).any (·.isDeferred)
  let known := note known "7.2.3" (others.any fun (other, _) => isDeferring other && !isRightBehind other)
  -- On a page the first segment says what it is, and behind its last one there is nothing (7.4.8, 7.4.9).
  let known := note known "7.4.8" (page ≠ 0 && known.info.isNone && kind ≠ .page)
  let known := note known "7.4.9" (page ≠ 0 && known.isOver)
  let results := named.filterMap (·.result)
  -- A region that waits is for one other segment, but for remarks (7.3.1; 8.2, steps 5 d and 5 e).
  let isTaken := kind.isRegion && named.any fun own => own.kind.isRegion && own.result.isNone
  let known := note known "7.3.1" (isTaken || !canName kind (named.map (·.kind)))
  let segments := known.segments.map fun (other, own) => match others.lookup other with
    | some isNeeded =>
      let result := if kind.isRegion && own.kind.isRegion then none else own.result
      (other, { own with isOver := own.isOver || !isNeeded, result })
    | none => (other, own)
  let add (result : Option Result) : List (Nat × Entry) :=
    (number, { kind, page, result, others := others.map (·.1), isOver := !isRetained, isDeferred }) :: segments
  let read {α : Type} (reader : Reader α) : Except Stop (α × Known) := do
    let (own, s) ← reader { data, stop, pos := 8 * first, left := known.left }
    return (own, { known with left := s.left, faults := s.faults ++ known.faults, segments := add none })
  match kind with
  | .symbols => let (own, known) ← read (readSymbolSegment results); return { known with segments := add (some own) }
  | .patterns => let (own, known) ← read readPatternSegment; return { known with segments := add (some own) }
  | .tables => let (own, known) ← read readTable; return { known with segments := add (some (.table (.of own))) }
  | .region content use =>
    let some about := known.info | refuse "7.4.8"
    -- Rows that such a page doesn't have yet have its first value (8.2, steps 2 and 3).
    let below := if about.height.isNone then about.pixel else 0
    let part (info : Info) : Bitmap := known.picture.part info.x info.y info.width info.height below
    let ((info, own), known) ← read <| match content with
      | .text => readTextSegment results
      | .halftone => readHalftoneSegment results
      | .generic => readGenericSegment length.isSome
      | .refinement => readRefinementSegment results part
    let known := note known "7.4.8.5" (!about.allows content use (!others.isEmpty) info)
    match use with
    -- It waits, with its place and its operator (steps 5 b and 5 e). One that refines nothing else can't.
    | .intermediate =>
      if content = .refinement && others.isEmpty then refuse "7.3.1"
      return { known with segments := add (some (.region info own)), isOpen := true }
    | .immediate _ => known.draw about info own first
  | .page =>
    if known.info.isSome then refuse "7.4.8"
    let (about, known) ← read readPageSegment
    let size := about.width * about.height.getD 0
    if known.left < size then throw (.limit "decoded data")
    return { known with info := some about, picture := .filled about.width (about.height.getD 0) about.pixel, left := known.left - size }
  | .endOfStripe =>
    let some about := known.info | refuse "7.4.8"
    let (last, known) ← read readStripeSegment
    return known.endStripe about last first
  | .endOfPage => return note { known with isOver := true, segments := add none } "7.4.9" (first ≠ stop)
  | .endOfFile => return note { known with segments := add none } "7.4.11" (first ≠ stop)
  | .profiles =>
    let isFirst := known.segments.isEmpty
    let (own, known) ← read readProfileSegment
    -- Those of the whole stream come first of all. A page has one list at most, with all of these and more (7.4.12).
    if page = 0 then return note { known with profiles := some own } "7.4.12" (!isFirst || known.profiles.isSome)
    else
      let isMore := known.profiles.any fun all => all.all own.contains
      return note { known with own := some own } "7.4.12" (known.own.isSome || !isMore)
  | .palette => throw (.unsupported "a palette of colors (T.88, 7.4.16)")
  | .extension =>
    let (own, known) ← read readExtensionSegment
    return { known with remarks := (.of page (others.map (·.1)), own) :: known.remarks }

/-- What comes of a page. -/
structure Page where
  about : PageInfo
  picture : Bitmap
  /-- What its extension segments say, and those of the whole stream. -/
  remarks : List (About × Extension)
  /-- The profiles that it keeps to (7.4.12), by their numbers in annex F. -/
  profiles : List Nat
  /-- What is wrong and leaves nothing open, in the order in which it was found. -/
  faults : List Fault
deriving Inhabited

/-- A page from its segments and those that are on no page, in the order of their numbers, which is that in which they need each other
(7.1). Where the page doesn't say how high it is, the last stripe does, and no region is behind it (7.4.9). A region that still waits at the
end is not on the page, and nothing should wait there (8.2, step 6). `needsEnd`: whether a segment has to say that the page is done. Where
no profile is said, it is the first one, which has everything (annex F). -/
def readPage (segments : List Segment) (atMost : Nat) (needsEnd : Bool := false) : Except Stop Page := do
  let segments := segments.mergeSort fun a b => a.header.number ≤ b.header.number
  let last := (segments.getLast?.map (·.stop)).getD 0
  let known ← segments.foldlM step { left := atMost }
  let some about := known.info | .error (.wrong ⟨last, .jbig2 "7.4.8"⟩)
  let isWaiting := known.segments.any fun (_, own) => own.result matches some (.region ..)
  let hasNoEnd := needsEnd && !known.isOver || about.height.isNone && known.isOpen
  let faults := (if isWaiting then [⟨last, .jbig2 "8.2"⟩] else []) ++ (if hasNoEnd then [⟨last, .jbig2 "7.4.9"⟩] else []) ++ known.faults
  let picture ← match about.height with
    | some _ => pure known.picture
    | none =>
      if known.done = 0 then .error (.wrong ⟨last, .jbig2 "7.4.9"⟩)
      if known.left < about.width * known.done then throw (.limit "decoded data")
      pure ((known.picture.grow known.done about.pixel).top known.done)
  let profiles := (known.own.orElse fun _ => known.profiles).getD [1]
  return { about, picture, faults := faults.reverse, remarks := known.remarks.reverse, profiles }

/-- The pages of a file by their numbers, each with what is on no page (clause 8, annex D), and what is wrong with the file: the first page
has the number 1 (7.2.6), there are as many as its header says, and it says whether a region has twelve adaptive pixels. What is wrong on
one page leaves the others. -/
def readPages (data : ByteArray) (atMost : Nat := 2 ^ 30) : Except Stop (List (Nat × Except Stop Page) × List Fault) := do
  let (header, segments, faults) ← readFile data
  let numbers := (segments.map (·.header.page)).eraseDups.filter (· ≠ 0)
  let faults := if numbers.head?.any (· ≠ 1) then ⟨0, .jbig2 "7.2.6"⟩ :: faults else faults
  let faults := if header.pages.any (· ≠ numbers.length) then ⟨0, .jbig2 "D.4.3"⟩ :: faults else faults
  let faults := if !header.isExtended && segments.any (·.isExtended) then ⟨0, .jbig2 "D.4.2"⟩ :: faults else faults
  let pages := numbers.map fun number =>
    (number, readPage (segments.filter fun own => own.header.page = 0 || own.header.page = number) atMost true)
  return (pages, faults)

end Pdf.Jbig2
