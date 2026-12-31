import Net.Wire.Codec

/-!
# Which records have come

A datagram can come twice, and somebody can send one again. So whoever reads DTLS keeps the numbers of the last records, "a
sliding receive window" (RFC 6347, 4.1.2.6), and takes none twice. DTLS 1.3 has the same window (RFC 9147, 4.5.1).
-/

namespace Net.Dtls

/-- The numbers of the records of one epoch that were right. -/
structure Window where
  /-- Its left edge: "Records that contain sequence numbers lower than the "left" edge of the window are rejected" (RFC 6347,
  4.1.2.6). -/
  left : Nat := 0
  /-- Those from there on that have come. -/
  seen : List Nat := []
deriving DecidableEq, Repr

/-- How many numbers fit between its edges: "A minimum window size of 32 MUST be supported, but a window size of 64 is preferred
and SHOULD be employed as the default" (RFC 6347, 4.1.2.6). -/
def Window.size : Nat := 64

/-- Whether no record with this number was taken yet: "For each received record, the receiver MUST verify that the record
contains a sequence number that does not duplicate the sequence number of any other record received during the life of this
session" (RFC 6347, 4.1.2.6). One on the left of the window may have come or not, so it counts as one that did. -/
def Window.isNew (own : Window) (number : Nat) : Bool :=
  own.left ≤ number && !own.seen.contains number

/-- With a record that was right: "The receive window is updated only if the MAC verification succeeds". The right edge is "the
highest validated sequence number value received on this session" (RFC 6347, 4.1.2.6), and the left one moves with it. -/
def Window.add (own : Window) (number : Nat) : Window :=
  let left := max own.left (number + 1 - size)
  { left, seen := number :: own.seen.filter (left ≤ ·) }

/-- What is new behind another record was new before it. -/
theorem Window.isNew_add {own : Window} {other number : Nat} (h : (own.add other).isNew number = true) :
    own.isNew number = true := by
  simp only [isNew, add, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_cons,
    List.mem_filter, not_or, not_and] at h ⊢
  exact ⟨decide_eq_true (Nat.le_trans (Nat.le_max_left _ _) (of_decide_eq_true h.1)), fun mem => h.2.2 mem h.1⟩

/-- What has come stays so. -/
theorem Window.isNew_foldl {own : Window} {number : Nat} (h : own.isNew number = false) (more : List Nat) :
    (more.foldl add own).isNew number = false := by
  induction more generalizing own with
  | nil => exact h
  | cons next more ih =>
    refine ih ?_
    cases again : (own.add next).isNew number with
    | false => rfl
    | true => exact absurd (isNew_add again) (by simp [h])

/-- spec 069 FR10: no record is taken twice, whatever comes between. -/
theorem Window.never_twice (own : Window) (number : Nat) (between : List Nat) :
    (between.foldl add (own.add number)).isNew number = false :=
  isNew_foldl (by simp [isNew, add]) between

end Net.Dtls
