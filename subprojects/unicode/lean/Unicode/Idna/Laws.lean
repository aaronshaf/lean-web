import Unicode.Idna.Processing
import Unicode.Normalization.QuickCheckData

/-!
# What holds for every domain name

The parts of UTS #46 and RFC 3492 whose texts say something of all inputs: labels put together again are the domain, what is encoded is ASCII and has no full stop, ToASCII succeeds exactly where nothing
was recorded, and a domain in ASCII without Punycode comes out in small letters (`toAscii_ascii`).
-/

namespace Unicode.Idna

/-! ## Labels -/

theorem labels_ne_nil : ∀ domain : List Nat, labels domain ≠ []
  | [] => by simp [labels]
  | c :: cs => by
    unfold labels
    split
    · simp
    · cases labels cs <;> simp

/-- Breaking a text at its full stops and joining the labels with one gives the text back (UTS #46 §4 step 3, §4.2 step 6). -/
theorem join_labels : ∀ domain : List Nat, join (labels domain) = domain
  | [] => rfl
  | c :: cs => by
    have ih := join_labels cs
    unfold labels
    split
    · next h =>
      subst h
      cases hl : labels cs with
      | nil => exact absurd hl (labels_ne_nil cs)
      | cons l ls => rw [hl] at ih; simp [join, ih]
    · cases hl : labels cs with
      | nil => exact absurd hl (labels_ne_nil cs)
      | cons l ls =>
        rw [hl] at ih
        cases ls with
        | nil => simpa [join] using ih
        | cons m ms => simpa [join] using ih

/-- No label of a text has a full stop in it. -/
theorem labels_have_no_stop : ∀ {domain l : List Nat}, l ∈ labels domain → 0x2E ∉ l
  | [], l, h => by simp [labels] at h; simp [h]
  | c :: cs, l, h => by
    unfold labels at h
    split at h
    · cases h with
      | head => simp
      | tail _ h => exact labels_have_no_stop h
    · next hc =>
      cases hl : labels cs with
      | nil => exact absurd hl (labels_ne_nil cs)
      | cons m ms =>
        rw [hl] at h
        cases h with
        | head =>
          have := labels_have_no_stop (domain := cs) (l := m) (by rw [hl]; exact .head _)
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => hc h.symm, this⟩
        | tail _ h => exact labels_have_no_stop (domain := cs) (by rw [hl]; exact .tail _ h)

theorem labels_of_no_stop : ∀ {l : List Nat}, 0x2E ∉ l → labels l = [l]
  | [], _ => rfl
  | c :: cs, h => by
    have hc : ¬c = 0x2E := fun hc => h (hc ▸ .head _)
    rw [labels, ite_eq_right hc, labels_of_no_stop fun h' => h (.tail _ h')]

theorem labels_append : ∀ {l : List Nat}, 0x2E ∉ l → ∀ rest : List Nat, labels (l ++ 0x2E :: rest) = l :: labels rest
  | [], _, _ => by simp [labels]
  | c :: cs, h, rest => by
    have hc : ¬c = 0x2E := fun hc => h (hc ▸ .head _)
    rw [List.cons_append, labels, ite_eq_right hc, labels_append fun h' => h (.tail _ h')]

/-- Labels without a full stop that are joined break into the same labels again, so step 2 of UTS #46 §4.2 has the labels already that the processing gave. -/
theorem labels_join : ∀ {ls : List (List Nat)}, ls ≠ [] → (∀ l ∈ ls, 0x2E ∉ l) → labels (join ls) = ls
  | [], h, _ => absurd rfl h
  | [l], _, h => labels_of_no_stop (h l (.head _))
  | l :: m :: ls, _, h => by
    rw [join, labels_append (h l (.head _)), labels_join (List.cons_ne_nil _ _) fun l hl => h l (.tail _ hl)]
    exact nofun

/-! ## Punycode is ASCII -/

namespace Punycode

/-- The parameters of Punycode (RFC 3492 §5). -/
theorem parameters : base = 36 ∧ tmin = 1 ∧ tmax = 26 ∧ skew = 38 ∧ damp = 700 ∧ initialBias = 72 ∧ initialN = 0x80 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The digits of Punycode (RFC 3492 §5): the letters are 0 to 25 in either case, `0` to `9` are 26 to 35, and nothing else is one. -/
theorem digits (c : Nat) :
    (c < 26 → digit? (0x41 + c) = some c ∧ digit? (0x61 + c) = some c) ∧ (c < 10 → digit? (0x30 + c) = some (26 + c)) ∧
      ((digit? c).isSome = true ↔ (0x41 ≤ c ∧ c ≤ 0x5A) ∨ (0x61 ≤ c ∧ c ≤ 0x7A) ∨ (0x30 ≤ c ∧ c ≤ 0x39)) := by
  unfold digit?
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_, ?_⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  · repeat' split
    all_goals simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, true_iff, false_iff]
    all_goals omega

theorem ofDigit_isAscii {d : Nat} (h : d < base) : isAscii (ofDigit d) = true := by
  have h : d < 36 := h
  unfold isAscii ofDigit
  rw [Nat.blt_eq]
  split <;> omega

/-- Every digit is one that a decoder reads as what it stands for (RFC 3492 §5). -/
theorem digit_ofDigit {d : Nat} (h : d < base) : digit? (ofDigit d) = some d := by
  have : ∀ d < 36, digit? (ofDigit d) = some d := by decide
  exact this d h

theorem ofDigit_ne_stop {d : Nat} (h : d < base) : ofDigit d ≠ 0x2E := by
  have h : d < 36 := h
  unfold ofDigit
  split <;> omega

theorem threshold_bounds (k bias : Nat) : 1 ≤ threshold k bias ∧ threshold k bias ≤ 26 := by
  unfold threshold tmin tmax
  split
  · omega
  · split <;> omega

/-- What holds for every digit holds for every code point that a delta is written with. -/
theorem writeDelta_all {p : Nat → Bool} (hp : ∀ d < base, p (ofDigit d) = true) (bias : Nat) :
    ∀ (rounds q k : Nat), q ≤ rounds → (writeDelta bias rounds q k).all p = true
  | 0, q, _, h => by
    have : q = 0 := Nat.le_zero.1 h
    subst this
    simp [writeDelta, hp 0 (by decide)]
  | rounds + 1, q, k, h => by
    have ⟨h1, h2⟩ := threshold_bounds k bias
    unfold writeDelta
    dsimp only
    split
    · next hq =>
      have : q < base := by unfold base; omega
      simp [hp q this]
    · next hq =>
      have hb : base = 36 := rfl
      have positive : 0 < base - threshold k bias := by omega
      have := Nat.mod_lt (q - threshold k bias) positive
      have small : threshold k bias + (q - threshold k bias) % (base - threshold k bias) < base := by omega
      have next : (q - threshold k bias) / (base - threshold k bias) ≤ rounds := by
        have := Nat.div_le_self (q - threshold k bias) (base - threshold k bias)
        omega
      simp only [List.all_cons, hp _ small, Bool.true_and]
      exact writeDelta_all hp bias rounds _ _ next

theorem writeOne_all {p : Nat → Bool} (hp : ∀ d < base, p (ofDigit d) = true) {n basics c : Nat} {w : Written} (h : w.output.all (·.all p) = true) :
    (writeOne n basics w c).output.all (·.all p) = true := by
  unfold writeOne
  split
  · exact h
  · split
    · simp only [List.all_cons, h, Bool.and_true]
      exact writeDelta_all hp _ _ _ _ (Nat.le_succ _)
    · exact h

theorem foldl_all {p : Nat → Bool} (hp : ∀ d < base, p (ofDigit d) = true) {n basics : Nat} : ∀ {input : List Nat} {w : Written}, w.output.all (·.all p) = true →
    (input.foldl (writeOne n basics) w).output.all (·.all p) = true
  | [], _, h => h
  | c :: input, w, h => foldl_all hp (input := input) (w := writeOne n basics w c) (writeOne_all hp h)

theorem writeAll_all {p : Nat → Bool} (hp : ∀ d < base, p (ofDigit d) = true) {basics : Nat} {input : List Nat} : ∀ {rounds n : Nat} {w : Written},
    w.output.all (·.all p) = true → (writeAll basics input rounds n w).output.all (·.all p) = true
  | 0, _, _, h => h
  | rounds + 1, n, w, h => by
    unfold writeAll
    split
    · exact h
    · exact writeAll_all hp (rounds := rounds) (foldl_all hp (by exact h))

/-- What is encoded has the basic code points of the text, the delimiter and digits. -/
theorem encode_all {p : Nat → Bool} {input : List Nat} (hp : ∀ d < base, p (ofDigit d) = true) (hd : p delimiter = true)
    (hb : ∀ c ∈ input, c < initialN → p c = true) : (encode input).all p = true := by
  unfold encode
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq]
    exact fun c ⟨hc, hl⟩ => hb c hc hl
  · split
    · rfl
    · simp [hd]
  · have := writeAll_all hp (basics := (input.filter (· < initialN)).length) (input := input) (rounds := input.length) (n := initialN)
      (w := { delta := 0, bias := initialBias, count := (input.filter (· < initialN)).length, output := [] }) rfl
    simpa [List.all_flatten, List.all_reverse] using this

/-- What is encoded has only basic code points (RFC 3492 §3.1, §3.2). -/
theorem encode_isAscii (input : List Nat) : (encode input).all isAscii = true :=
  encode_all (fun _ => ofDigit_isAscii) rfl fun c _ h => by unfold isAscii; rw [Nat.blt_eq]; exact h

/-- A text without a full stop has none in its Punycode. -/
theorem encode_ne_stop {input : List Nat} (h : 0x2E ∉ input) : 0x2E ∉ encode input := fun hs => by
  have := encode_all (p := (· != 0x2E)) (input := input) (fun d hd => bne_iff_ne.2 (ofDigit_ne_stop hd)) (by decide) fun c hc _ => bne_iff_ne.2 fun e => h (e ▸ hc)
  exact absurd rfl (bne_iff_ne.1 (List.all_eq_true.1 this _ hs))

/-! ## What is decoded -/

theorem readAll_ge : ∀ {rounds n i bias : Nat} {output input text : List Nat}, initialN ≤ n → readAll rounds n i bias output input = some text → ∀ c ∈ text, c ∈ output ∨ initialN ≤ c
  | _, _, _, _, _, [], _, _, h, c, hc => by
    rw [readAll] at h
    cases h
    exact .inl hc
  | 0, _, _, _, _, _ :: _, _, _, h, _, _ => by cases h
  | rounds + 1, n, i, bias, output, _ :: _, _, hn, h, c, hc => by
    unfold readAll at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · rcases readAll_ge (rounds := rounds) (Nat.le_trans hn (Nat.le_add_right _ _)) h c hc with hc | hc
        · simp only [insertAt, List.mem_append, List.mem_cons] at hc
          rcases hc with hc | rfl | hc
          · exact .inl (List.mem_of_mem_take hc)
          · exact .inr (Nat.le_trans hn (Nat.le_add_right _ _))
          · exact .inl (List.mem_of_mem_drop hc)
        · exact .inr hc

/-- A basic code point of what is decoded is one of the Punycode: the deltas stand for others only (RFC 3492 §6.2, where _n_ begins at 80 in hexadecimal). So a label without a full stop stands for none with one. -/
theorem decode_basic {input text : List Nat} (h : decode input = some text) {c : Nat} (hc : c ∈ text) : c ∈ input ∨ initialN ≤ c := by
  unfold decode at h
  dsimp only at h
  split at h
  · rcases readAll_ge (Nat.le_refl _) h c hc with hc | hc
    · refine .inl ?_
      unfold parts at hc
      dsimp only at hc
      split at hc
      · cases hc
      · cases hc
      · exact List.mem_of_mem_take hc
    · exact .inr hc
  · cases h

end Punycode

/-! ## The processing -/

variable {db : Database} {flags : Flags} {domain : List Nat}

theorem behindPrefix?_eq {label rest : List Nat} (h : behindPrefix? label = some rest) : label = prefix_ ++ rest := by
  unfold behindPrefix? at h
  split at h
  · cases h; rfl
  · cases h

theorem convert_no_stop {label : List Nat} (h : 0x2E ∉ label) : 0x2E ∉ (convert flags label).label := by
  unfold convert
  split
  · exact h
  · next rest hr =>
    split
    · exact h
    · split
      · exact h
      · next text ht =>
        intro hs
        rcases Punycode.decode_basic ht hs with hs | hs
        · exact h (behindPrefix?_eq hr ▸ List.mem_append_right _ hs)
        · exact absurd hs (by decide)

/-- No label that the processing gives has a full stop in it, so criterion 5 (UTS #46 §4.1) says nothing of a label that comes there, whatever its Punycode stands for. -/
theorem process_has_no_stop : ∀ l ∈ (process db flags domain).1, 0x2E ∉ l := by
  simp only [process, List.map_map, List.mem_map, Function.comp]
  rintro _ ⟨l, hl, rfl⟩
  exact convert_no_stop (labels_have_no_stop hl)

theorem process_ne_nil : (process db flags domain).1 ≠ [] := by
  simp only [process, List.map_map, ne_eq, List.map_eq_nil_iff]
  exact labels_ne_nil _

/-- Breaking the result into labels again (UTS #46 §4.2, step 2) gives the labels that `toAsciiWithErrors` takes. -/
theorem labels_of_the_result : labels (join (process db flags domain).1) = (process db flags domain).1 := labels_join process_ne_nil process_has_no_stop

/-! ## ToASCII -/

/-- ToASCII succeeds exactly when nothing was recorded (UTS #46 §4.2, steps 5 and 6). -/
theorem toAscii_eq_ok {d : List Nat} : toAscii db flags domain = .ok d ↔ toAsciiWithErrors db flags domain = { domain := d, errors := [] } := by
  unfold toAscii
  split
  · next h => rw [h]; simp
  · next errors hne h =>
    rw [h]
    constructor
    · intro h; cases h
    · intro h; simp only [Result.mk.injEq] at h; exact absurd h.2 hne

theorem labelToAscii_isAscii {label : List Nat} (h : (labelToAscii label).2 = []) : (labelToAscii label).1.all isAscii = true := by
  unfold labelToAscii at h ⊢
  split
  · next h => exact h
  · split
    · next h' => simp_all
    · simp only [List.all_append, Punycode.encode_isAscii, Bool.and_true]; rfl

theorem join_isAscii : ∀ {ls : List (List Nat)}, (∀ l ∈ ls, l.all isAscii = true) → (join ls).all isAscii = true
  | [], _ => rfl
  | [l], h => h l (.head _)
  | l :: m :: ls, h => by
    have := join_isAscii (ls := m :: ls) fun l hl => h l (.tail _ hl)
    simp only [join, List.all_append, List.all_cons, h l (.head _), this, Bool.and_true]; rfl

/-- spec 061 FR11: what ToASCII gives is ASCII (UTS #46 §4.2), so a name for the network has no other character. -/
theorem toAscii_isAscii {d : List Nat} (h : toAscii db flags domain = .ok d) : d.all isAscii = true := by
  rw [toAscii_eq_ok] at h
  unfold toAsciiWithErrors at h
  simp only [Result.mk.injEq, List.append_eq_nil_iff] at h
  obtain ⟨rfl, ⟨_, h⟩, _⟩ := h
  refine join_isAscii fun l hl => ?_
  simp only [List.map_map, List.mem_map, Function.comp] at hl
  obtain ⟨text, ht, rfl⟩ := hl
  refine labelToAscii_isAscii ?_
  simp only [List.flatMap_eq_nil_iff, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
  exact h text ht

/-- A label with a character beyond ASCII becomes “xn--” and its Punycode, where nothing is wrong with it. -/
theorem labelToAscii_eq {label : List Nat} (ha : label.all isAscii = false) (h : (labelToAscii label).2 = []) : (labelToAscii label).1 = prefix_ ++ Punycode.encode label := by
  unfold labelToAscii at h ⊢
  rw [ha] at h ⊢
  simp only [Bool.false_eq_true, ite_false] at h ⊢
  split
  · next hs => rw [ite_eq_left hs] at h; cases h
  · rfl

/-- spec 061 FR11: the labels of what ToASCII gives are those of the processing, each that has a character beyond ASCII as “xn--” and its Punycode, which is the form that DNS and older protocols ask for
(RFC 5891 §3.1, §3.2). -/
theorem toAscii_labels {d : List Nat} (h : toAscii db flags domain = .ok d) :
    labels d = (process db flags domain).1.map fun l => if l.all isAscii then l else prefix_ ++ Punycode.encode l := by
  rw [toAscii_eq_ok] at h
  unfold toAsciiWithErrors at h
  simp only [Result.mk.injEq, List.append_eq_nil_iff] at h
  obtain ⟨rfl, ⟨_, h⟩, _⟩ := h
  simp only [List.flatMap_eq_nil_iff, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
  have hmap : ((process db flags domain).1.map labelToAscii).map (·.1) = (process db flags domain).1.map fun l => if l.all isAscii then l else prefix_ ++ Punycode.encode l := by
    rw [List.map_map]
    refine List.map_congr_left fun l hl => ?_
    simp only [Function.comp]
    cases ha : l.all isAscii with
    | true => simp [labelToAscii, ha]
    | false => rw [labelToAscii_eq ha (h l hl)]; simp
  rw [hmap]
  refine labels_join (by simpa using process_ne_nil) ?_
  simp only [List.mem_map]
  rintro _ ⟨l, hl, rfl⟩
  have hs := process_has_no_stop l hl
  split
  · exact hs
  · intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact absurd hm (by decide)
    · exact Punycode.encode_ne_stop hs hm

/-! ## A domain in ASCII -/

/-- What the table makes of ASCII: a capital letter becomes a small one, and everything else stays (UTS #46 §5). It is `Idna2008.lowercase`, which RFC 5891 §5.3 asks for. -/
def small (c : Nat) : Nat := if 0x41 ≤ c ∧ c ≤ 0x5A then c + 0x20 else c

/-- What a proof about a domain in ASCII asks of a version, one character after the other: what it is mapped to, that it stays in every text that is normalized, and which status it has afterwards. -/
def isPlain (db : Database) (c : Nat) : Bool :=
  mapOne db false c == [small c] && mapOne db true c == [small c] && db.quickCheckOf .nfc c == .Yes && Nat.beq (db.canonicalCombiningClass c) 0 &&
    isStatusAllowed db false (small c) && isStatusAllowed db true (small c) && !isMark db c && !([.R, .AL, .AN].contains (db.bidiClass c))

/-- Every character of ASCII is such a one, in each version. -/
theorem ascii_is_plain : ∀ db ∈ editions, ((List.range 0x80).all fun c => isPlain db c && isAscii (small c)) = true := by decide +kernel

theorem isPlain_of_isAscii (hdb : db ∈ editions) {c : Nat} (h : isAscii c = true) : isPlain db c = true ∧ isAscii (small c) = true := by
  have hc : c < 0x80 := by unfold isAscii at h; rwa [Nat.blt_eq] at h
  exact Bool.and_eq_true_iff.1 (List.all_eq_true.1 (ascii_is_plain db hdb) c (List.mem_range.2 hc))

theorem isAscii_map_small (hdb : db ∈ editions) {text : List Nat} (h : text.all isAscii = true) : (text.map small).all isAscii = true := by
  simp only [List.all_map, List.all_eq_true, Function.comp] at h ⊢
  exact fun c hc => (isPlain_of_isAscii hdb (h c hc)).2

/-- A text in ASCII is in NFC. -/
theorem normalize_ascii (hdb : db ∈ editions) {text : List Nat} (h : text.all isAscii = true) : db.normalize .nfc text = text := by
  refine (Database.editions_are_quick hdb).normalize_of_quickCheck_yes ?_
  have after (last : Nat) : db.quickCheckAfter .nfc last .Yes text = .Yes := by
    induction text generalizing last with
    | nil => rfl
    | cons c text ih =>
      rw [List.all_cons, Bool.and_eq_true] at h
      have := (isPlain_of_isAscii hdb h.1).1
      simp only [isPlain, Bool.and_eq_true, beq_iff_eq] at this
      have hq : db.quickCheckOf .nfc c = .Yes := this.1.1.1.1.1.2
      have hz : db.canonicalCombiningClass c = 0 := Nat.eq_of_beq_eq_true this.1.1.1.1.2
      rw [Database.quickCheckAfter, hq, hz]
      show (match Nat.blt 0 last && Nat.blt 0 0, QuickCheck.Yes with
        | true, _ | _, .No => QuickCheck.No
        | _, .Maybe => db.quickCheckAfter .nfc 0 .Maybe text
        | _, .Yes => db.quickCheckAfter .nfc 0 .Yes text) = .Yes
      rw [show Nat.blt 0 0 = false from rfl, Bool.and_false]
      exact ih h.2 0
  exact after 0

/-- A text in ASCII has no joiner that could stand at a wrong place. -/
theorem joinerErrors_ascii {text : List Nat} (h : text.all isAscii = true) (before : List Nat) : joinerErrors db before text = [] := by
  induction text generalizing before with
  | nil => rfl
  | cons c text ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have hc : c < 0x80 := by have := h.1; unfold isAscii at this; rwa [Nat.blt_eq] at this
    have h1 : ¬c = 0x200C := by omega
    have h2 : ¬c = 0x200D := by omega
    simp [joinerErrors, h1, h2, ih h.2]

/-- spec 061 FR11 (URL §3.3, domain parser ToASCII, with the flags of a URL): a domain in ASCII that has no label in Punycode comes out in small letters, and nothing is wrong with it. -/
theorem toAscii_ascii (hdb : db ∈ editions) (ha : domain.all isAscii = true) (hp : ∀ l ∈ labels (domain.map small), behindPrefix? l = none)
    (hh : flags.checkHyphens = false) (hs : flags.useStd3AsciiRules = false) (hv : flags.verifyDnsLength = false) :
    toAscii db flags domain = .ok (domain.map small) := by
  have hmapped : domain.flatMap (mapOne db flags.transitionalProcessing) = domain.map small := by
    clear hp
    induction domain with
    | nil => rfl
    | cons c domain ih =>
      rw [List.all_cons, Bool.and_eq_true] at ha
      have := (isPlain_of_isAscii hdb ha.1).1
      simp only [isPlain, Bool.and_eq_true, beq_iff_eq] at this
      rw [List.flatMap_cons, ih ha.2]
      cases flags.transitionalProcessing with
      | false => rw [this.1.1.1.1.1.1.1]; rfl
      | true => rw [this.1.1.1.1.1.1.2]; rfl
  have hall := isAscii_map_small hdb ha
  have hlabels : ∀ l ∈ labels (domain.map small), l.all isAscii = true := by
    have all : ∀ {text : List Nat}, text.all isAscii = true → ∀ l ∈ labels text, l.all isAscii = true := by
      intro text
      induction text with
      | nil => simp [labels]
      | cons c text ih =>
        intro h l hl
        rw [List.all_cons, Bool.and_eq_true] at h
        unfold labels at hl
        split at hl
        · cases hl with
          | head => rfl
          | tail _ hl => exact ih h.2 l hl
        · split at hl
          · next m ms hm =>
            cases hl with
            | head => rw [List.all_cons, h.1, ih h.2 m (hm ▸ .head _)]; rfl
            | tail _ hl => exact ih h.2 l (hm ▸ .tail _ hl)
          · next hm => exact absurd hm (labels_ne_nil _)
    exact all hall
  have hstatus : ∀ c ∈ domain.map small, isStatusAllowed db flags.transitionalProcessing c = true ∧ isMark db c = false ∧ [BidiClass.R, .AL, .AN].contains (db.bidiClass c) = false := by
    intro c hc
    have hc' := List.all_eq_true.1 hall c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    have hd := (isPlain_of_isAscii hdb (List.all_eq_true.1 ha d hd)).1
    have hc := (isPlain_of_isAscii hdb hc').1
    simp only [isPlain, Bool.and_eq_true, Bool.not_eq_true'] at hd hc
    refine ⟨?_, hc.1.2, hc.2⟩
    cases flags.transitionalProcessing with
    | false => exact hd.1.1.1.2
    | true => exact hd.1.1.2
  have hmem : ∀ l ∈ labels (domain.map small), ∀ c ∈ l, c ∈ domain.map small := by
    have all : ∀ text : List Nat, ∀ l ∈ labels text, ∀ c ∈ l, c ∈ text := by
      intro text
      induction text with
      | nil => simp [labels]
      | cons d text ih =>
        intro l hl c hc
        unfold labels at hl
        split at hl
        · cases hl with
          | head => cases hc
          | tail _ hl => exact .tail _ (ih l hl c hc)
        · split at hl
          · next m ms hm =>
            cases hl with
            | head =>
              cases hc with
              | head => exact .head _
              | tail _ hc => exact .tail _ (ih m (hm ▸ .head _) c hc)
            | tail _ hl => exact .tail _ (ih l (hm ▸ .tail _ hl) c hc)
          · next hm => exact absurd hm (labels_ne_nil _)
    exact all _
  have hconvert : (labels (domain.map small)).map (convert flags) = (labels (domain.map small)).map fun l => { label := l, next := some flags.transitionalProcessing } := by
    refine List.map_congr_left fun l hl => ?_
    rw [convert, hp l hl]
  have htexts : (process db flags domain).1 = labels (domain.map small) := by
    simp only [process, hmapped, normalize_ascii hdb hall, hconvert, List.map_map, Function.comp_def, List.map_id']
  have hbidi : isBidiDomain db (labels (domain.map small)).flatten = false := by
    simp only [isBidiDomain, List.any_eq_false, List.mem_flatten]
    rintro c ⟨l, hl, hc⟩
    simpa using (hstatus c (hmem l hl c hc)).2.2
  have herrors : (process db flags domain).2 = [] := by
    simp only [process, hmapped, normalize_ascii hdb hall, hconvert, List.map_map, Function.comp_def, List.map_id', List.flatMap_map, List.nil_append, hbidi]
    refine List.flatMap_eq_nil_iff.2 fun l hl => ?_
    have hstop := labels_have_no_stop hl
    have hmark : (l.head?.map (isMark db)).getD false = false := by
      cases l with
      | nil => rfl
      | cons c l => exact (hstatus c (hmem _ hl c (.head _))).2.1
    have hall' : l.all (isStatusAllowed db flags.transitionalProcessing) = true := List.all_eq_true.2 fun c hc => (hstatus c (hmem l hl c hc)).1
    simp [criteria, hh, hs, joinerErrors_ascii (hlabels l hl), normalize_ascii hdb (hlabels l hl), hp l hl, hstop, hmark, hall']
  have hself : ∀ l ∈ labels (domain.map small), labelToAscii l = (l, []) := fun l hl => by rw [labelToAscii, ite_eq_left (hlabels l hl)]
  rw [toAscii_eq_ok]
  have hpair : process db flags domain = (labels (domain.map small), []) := Prod.ext htexts herrors
  have h1 : ((labels (domain.map small)).map labelToAscii).map (·.1) = labels (domain.map small) := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (labels (domain.map small))]
    exact List.map_congr_left fun l hl => by simp [hself l hl]
  have h2 : ((labels (domain.map small)).map labelToAscii).flatMap (·.2) = [] := by
    simp only [List.flatMap_map, List.flatMap_eq_nil_iff]
    exact fun l hl => by rw [hself l hl]
  simp only [toAsciiWithErrors, hpair, h1, h2, hv, join_labels, Bool.false_eq_true, ite_false, List.append_nil]

end Unicode.Idna
