import Unicode.Idna.Derivation
import Unicode.Idna.Idna2008
import Unicode.Idna.Laws

/-!
# Test cases for domain names

The examples of RFC 3492, and what `IdnaTestV2.txt` doesn't reach, for it has every flag but one as it is by default: what each flag changes, and input that is no Punycode.
`unicode/idna` runs the whole file.
-/

namespace Unicode.IdnaTest

open Idna

/-- The code points of a string. -/
def points (s : String) : List Nat := s.toList.map (·.toNat)

/-! ## Punycode -/

/-- The sample strings of RFC 3492 §7.1, from A to S, each with its Punycode. -/
def samples : List (List Nat × String) := [
  ([0x0644, 0x064A, 0x0647, 0x0645, 0x0627, 0x0628, 0x062A, 0x0643, 0x0644, 0x0645, 0x0648, 0x0634, 0x0639, 0x0631, 0x0628, 0x064A, 0x061F], "egbpdaj6bu4bxfgehfvwxn"),
  ([0x4ED6, 0x4EEC, 0x4E3A, 0x4EC0, 0x4E48, 0x4E0D, 0x8BF4, 0x4E2D, 0x6587], "ihqwcrb4cv8a8dqg056pqjye"),
  ([0x4ED6, 0x5011, 0x7232, 0x4EC0, 0x9EBD, 0x4E0D, 0x8AAA, 0x4E2D, 0x6587], "ihqwctvzc91f659drss3x8bo0yb"),
  ([0x50, 0x72, 0x6F, 0x10D, 0x70, 0x72, 0x6F, 0x73, 0x74, 0x11B, 0x6E, 0x65, 0x6D, 0x6C, 0x75, 0x76, 0xED, 0x10D, 0x65, 0x73, 0x6B, 0x79], "Proprostnemluvesky-uyb24dma41a"),
  ([0x05DC, 0x05DE, 0x05D4, 0x05D4, 0x05DD, 0x05E4, 0x05E9, 0x05D5, 0x05D8, 0x05DC, 0x05D0, 0x05DE, 0x05D3, 0x05D1, 0x05E8, 0x05D9, 0x05DD, 0x05E2, 0x05D1, 0x05E8, 0x05D9, 0x05EA],
    "4dbcagdahymbxekheh6e0a7fei0b"),
  ([0x092F, 0x0939, 0x0932, 0x094B, 0x0917, 0x0939, 0x093F, 0x0928, 0x094D, 0x0926, 0x0940, 0x0915, 0x094D, 0x092F, 0x094B, 0x0902, 0x0928, 0x0939, 0x0940, 0x0902, 0x092C, 0x094B, 0x0932,
    0x0938, 0x0915, 0x0924, 0x0947, 0x0939, 0x0948, 0x0902], "i1baa7eci9glrd9b2ae1bj0hfcgg6iyaf8o0a1dig0cd"),
  ([0x306A, 0x305C, 0x307F, 0x3093, 0x306A, 0x65E5, 0x672C, 0x8A9E, 0x3092, 0x8A71, 0x3057, 0x3066, 0x304F, 0x308C, 0x306A, 0x3044, 0x306E, 0x304B], "n8jok5ay5dzabd5bym9f0cm5685rrjetr6pdxa"),
  ([0xC138, 0xACC4, 0xC758, 0xBAA8, 0xB4E0, 0xC0AC, 0xB78C, 0xB4E4, 0xC774, 0xD55C, 0xAD6D, 0xC5B4, 0xB97C, 0xC774, 0xD574, 0xD55C, 0xB2E4, 0xBA74, 0xC5BC, 0xB9C8, 0xB098, 0xC88B, 0xC744, 0xAE4C],
    "989aomsvi5e83db1d2a355cv1e0vak1dwrv93d5xbh15a0dt30a5jpsd879ccm6fea98c"),
  ([0x043F, 0x043E, 0x0447, 0x0435, 0x043C, 0x0443, 0x0436, 0x0435, 0x043E, 0x043D, 0x0438, 0x043D, 0x0435, 0x0433, 0x043E, 0x0432, 0x043E, 0x0440, 0x044F, 0x0442, 0x043F, 0x043E, 0x0440, 0x0443,
    0x0441, 0x0441, 0x043A, 0x0438], "b1abfaaepdrnnbgefbadotcwatmq2g4l"),
  ([0x50, 0x6F, 0x72, 0x71, 0x75, 0xE9, 0x6E, 0x6F, 0x70, 0x75, 0x65, 0x64, 0x65, 0x6E, 0x73, 0x69, 0x6D, 0x70, 0x6C, 0x65, 0x6D, 0x65, 0x6E, 0x74, 0x65, 0x68, 0x61, 0x62, 0x6C, 0x61, 0x72, 0x65,
    0x6E, 0x45, 0x73, 0x70, 0x61, 0xF1, 0x6F, 0x6C], "PorqunopuedensimplementehablarenEspaol-fmd56a"),
  ([0x54, 0x1EA1, 0x69, 0x73, 0x61, 0x6F, 0x68, 0x1ECD, 0x6B, 0x68, 0xF4, 0x6E, 0x67, 0x74, 0x68, 0x1EC3, 0x63, 0x68, 0x1EC9, 0x6E, 0xF3, 0x69, 0x74, 0x69, 0x1EBF, 0x6E, 0x67, 0x56, 0x69, 0x1EC7,
    0x74], "TisaohkhngthchnitingVit-kjcr8268qyxafd2f1b9g"),
  ([0x33, 0x5E74, 0x42, 0x7D44, 0x91D1, 0x516B, 0x5148, 0x751F], "3B-ww4c5e180e575a65lsy2b"),
  ([0x5B89, 0x5BA4, 0x5948, 0x7F8E, 0x6075] ++ points "-with-SUPER-MONKEYS", "-with-SUPER-MONKEYS-pc58ag80a8qai00g7n9n"),
  (points "Hello-Another-Way-" ++ [0x305D, 0x308C, 0x305E, 0x308C, 0x306E, 0x5834, 0x6240], "Hello-Another-Way--fc4qua05auwb3674vfr0b"),
  ([0x3072, 0x3068, 0x3064, 0x5C4B, 0x6839, 0x306E, 0x4E0B, 0x32], "2-u9tlzr9756bt3uc0v"),
  ([0x4D, 0x61, 0x6A, 0x69, 0x3067, 0x4B, 0x6F, 0x69, 0x3059, 0x308B, 0x35, 0x79D2, 0x524D], "MajiKoi5-783gue6qz075azm5e"),
  ([0x30D1, 0x30D5, 0x30A3, 0x30FC, 0x64, 0x65, 0x30EB, 0x30F3, 0x30D0], "de-jg4avhby1noc0d"),
  ([0x305D, 0x306E, 0x30B9, 0x30D4, 0x30FC, 0x30C9, 0x3067], "d9juau41awczczp"),
  (points "-> $1.00 <-", "-> $1.00 <--")]

/-- spec 061 FR11: every sample of RFC 3492 §7.1 is encoded and decoded as it is printed there. Sample I has a capital `D` in the text, which notes the case of a letter (appendix A); an encoder writes
only small letters, and a decoder takes both (§5). -/
theorem punycode_samples :
    (samples.all fun (text, code) => Punycode.encode text == points code && Punycode.decode (points code) == some text) = true ∧
      Punycode.decode (points "b1abfaaepdrnnbgefbaDotcwatmq2g4l") = samples[8]?.map (·.1) := by
  decide +kernel

/-- spec 061 FR11: what is no Punycode (§6.2): a digit that is none, a delta that doesn't end, a code point in front of the delimiter that is not basic, a number beyond the last code point, and a
delimiter in front of everything, which is no digit. Nothing at all stands for nothing. -/
theorem wrong_punycode :
    ["a!", "0", "99999999", "-a", "-"].all (fun code => Punycode.decode (points code) == none) = true ∧ Punycode.decode [0xE4, 0x2D, 0x61] = none ∧
      Punycode.decode [] = some [] ∧ Punycode.encode [] = [] ∧ Punycode.encode [0x10FFFF] = points "dn32g" ∧ Punycode.decode (points "dn32g") = some [0x10FFFF] ∧
      -- One more would be 110000.
      Punycode.decode (points "en32g") = none := by
  decide +kernel

/-! ## The flags -/

/-- No flag is on but those that `with` turns on. -/
def none_ : Flags := { checkHyphens := false, checkBidi := false, checkJoiners := false, useStd3AsciiRules := false, verifyDnsLength := false }

def ascii (flags : Flags) (domain : String) : Except (List Error) String :=
  (toAscii reference flags (points domain)).map fun d => .ofList (d.map Char.ofNat)

/-- An outcome that can be compared. -/
def shown (flags : Flags) (domain : String) : String := match ascii flags domain with
  | .ok d => d
  | .error es => " ".intercalate (es.map Error.name)

/-- spec 061 FR11: each flag (UTS #46 §4, §4.2) refuses what it is about, and without it the same domain goes through. -/
theorem flags_refuse_what_they_are_about :
    -- Two hyphens in the middle, and one at an end.
    shown none_ "ab--c.-d" = "ab--c.-d" ∧ shown { none_ with checkHyphens := true } "ab--c.-d" = "V2 V3" ∧
    -- An underscore.
    shown none_ "a_b" = "a_b" ∧ shown { none_ with useStd3AsciiRules := true } "a_b" = "U1" ∧
    -- An empty label, the root label, and nothing at all.
    shown none_ "a..b" = "a..b" ∧ shown { none_ with verifyDnsLength := true } "a..b" = "A4_2" ∧ shown none_ "a." = "a." ∧
    shown { none_ with verifyDnsLength := true } "a." = "A4_2" ∧ shown none_ "" = "" ∧ shown { none_ with verifyDnsLength := true } "" = "A4_1 A4_2" ∧
    -- ZERO WIDTH NON-JOINER between two Latin letters, and ZERO WIDTH JOINER.
    shown none_ "a\u200Cb" = "xn--ab-j1t" ∧ shown { none_ with checkJoiners := true } "a\u200Cb" = "C1" ∧ shown { none_ with checkJoiners := true } "a\u200Db" = "C2" ∧
    -- A label that begins with a digit, in a domain with a Hebrew one.
    shown none_ "0a.\u05D0" = "0a.xn--4db" ∧ shown { none_ with checkBidi := true } "0a.\u05D0" = "B1" ∧
    -- The sharp s, small and capital.
    shown none_ "Fa\u00DF.\u1E9E" = "xn--fa-hia.xn--zca" ∧ shown { none_ with transitionalProcessing := true } "Fa\u00DF.\u1E9E" = "fass.ss" := by
  decide +kernel

/-- spec 061 FR11: Punycode that can't be converted is an error, and stays as it is without one where the caller says so (UTS #46 §4, step 4.1). A label in ASCII behind the prefix is an error either
way, and so is one that is not in NFC, or that has the prefix again. -/
theorem labels_in_punycode :
    shown none_ "xn--0" = "P4" ∧ shown { none_ with ignoreInvalidPunycode := true } "xn--0" = "xn--0" ∧
    shown { none_ with ignoreInvalidPunycode := true } "xn--a-" = "P4" ∧ shown none_ "xn--u-ccb" = "V1" ∧ shown none_ "xn--xn---epa" = "V4" ∧ shown none_ "XN--FA-HIA" = "xn--fa-hia" ∧
    (toUnicode reference none_ (points "xn--fa-hia.xn--0.b")) = { domain := points "fa\u00DF.xn--0.b", errors := [.p4] } := by
  decide +kernel

/-- spec 061 FR11: a joiner stands behind a virama, or, when it is U+200C, between two letters that join across it, with marks between them (RFC 5892, appendix A.1 and A.2). U+200C joins with nothing
itself, so two in a row are both wrong. -/
theorem joiners_in_their_contexts :
    let joins (text : List Nat) := joinerErrors reference [] text
    -- KA, VIRAMA, and both joiners before SSA.
    joins [0x915, 0x94D, 0x200C, 0x937] = [] ∧ joins [0x915, 0x94D, 0x200D, 0x937] = [] ∧ joins [0x915, 0x200D, 0x937] = [.c2] ∧
    -- BEH, and BEH with a FATHA on either side; ALEF joins only to its right, so nothing goes on behind it.
    joins [0x628, 0x200C, 0x628] = [] ∧ joins [0x628, 0x64E, 0x200C, 0x64E, 0x628] = [] ∧ joins [0x627, 0x200C, 0x628] = [.c1] ∧ joins [0x628, 0x200C, 0x627] = [] ∧
    joins [0x628, 0x200D, 0x628] = [.c2] ∧ joins [0x200C] = [.c1] ∧ joins [0x628, 0x200C] = [.c1] ∧ joins [0x628, 0x200C, 0x200C, 0x628] = [.c1, .c1] := by
  decide +kernel

/-- spec 061 FR11: table 2 of UTS #46 (§4.5), an example for each kind of input: each with what ToUnicode makes of it, or with what is wrong. -/
theorem examples_of_table_2 :
    let row (isTransitional : Bool) (domain : List Nat) := (toUnicode reference { transitionalProcessing := isTransitional } domain)
    let is (domain : List Nat) (becomes : List Nat) (errors : List Error := []) (isTransitional : Bool := false) : Bool := row isTransitional domain == { domain := becomes, errors }
    is (points "Blo\u00DF.de") (points "bloss.de") [] true ∧ is (points "Blo\u00DF.de") (points "blo\u00DF.de") ∧ is (points "BLO\u1E9E.de") (points "blo\u00DF.de") ∧
    is (points "xn--blo-7ka.de") (points "blo\u00DF.de") ∧ is (points "xn--blo-7ka.de") (points "blo\u00DF.de") [] true ∧ is (points "u\u0308.com") (points "\u00FC.com") ∧
    is (points "xn--tda.com") (points "\u00FC.com") ∧ is (points "xn--u-ccb.com") (points "u\u0308.com") [.v1] ∧ is (points "a\u2488com") (points "a\u2488com") [.v7] ∧
    is (points "xn--a-ecp.ru") (points "a\u2488.ru") [.v7] ∧ is (points "xn--0.pt") (points "xn--0.pt") [.p4] ∧
    is [0x65E5, 0x672C, 0x8A9E, 0x3002, 0xFF2A, 0xFF30] ([0x65E5, 0x672C, 0x8A9E] ++ points ".jp") ∧ is (points "\u2615.us") (points "\u2615.us") := by
  decide +kernel

/-- spec 061 FR11: what stands in Punycode is looked at and not mapped (UTS #46 §4), so a sharp s stays one there even with transitional processing, and a capital letter that it stands for is an error. -/
theorem punycode_is_not_mapped :
    shown { none_ with transitionalProcessing := true } "xn--fu-hia.de" = "xn--fu-hia.de" ∧ Punycode.decode (points "fu-hia") = some (points "fu\u00DF") ∧
      Punycode.encode (points "\u00C4") = points "7ba" ∧ shown none_ "xn--7ba" = "V7" ∧ shown none_ "\u00C4" = "xn--4ca" ∧ Punycode.encode (points "\u00FCB") = points "B-dha" := by
  decide +kernel

/-- spec 061 FR11: the processing changes nothing in what it gave without an error (UTS #46 §4), also where labels are in Punycode or have a character that is mapped. With transitional processing it can
([the page](../../../../docs/spec-issues/uts46-processing-twice.md)): what stands in Punycode is not mapped the first time, and it is the second time. -/
theorem processing_again :
    let twice (isTransitional : Bool) (domain : List Nat) : List Nat × List Nat :=
      let once := process reference { transitionalProcessing := isTransitional } domain
      (join once.1, join (process reference { transitionalProcessing := isTransitional } (join once.1)).1)
    ["Blo\u00DF.de", "u\u0308.com", "xn--tda.com", "\uFF2A\uFF30.\u3002a", "\u05D0\u0661.xn--4db", "a\u00AD\u200Bb", "xn--fa-hia.de"].all (fun s =>
      let (once, again) := twice false (points s)
      once == again) = true ∧
    twice true (points "xn--fa-hia.de") = (points "fa\u00DF.de", points "fass.de") := by
  decide +kernel

/-- spec 061 FR11 (UTS #46 §4.4): ToUnicode in front of a lookup by RFC 5891 maps what somebody writes to what that takes, and leaves it what it refuses: the heart goes through the one and not through the
other. -/
theorem preprocessing_for_idna2008 :
    let prepared (s : String) := (toUnicode reference {} (points s)).domain
    let found (domain : List Nat) : List Nat ⊕ Idna2008.Refusal := match Idna2008.lookup reference domain with
      | .ok d => .inl d
      | .error why => .inr why
    prepared "B\u00FCcher.DE" = points "b\u00FCcher.de" ∧ found (prepared "B\u00FCcher.DE") = .inl (points "xn--bcher-kva.de") ∧
    toUnicode reference {} (points "\u2665") = { domain := points "\u2665", errors := [] } ∧ found (prepared "\u2665") = .inr (.character 0x2665) := by
  decide +kernel

/-- spec 061 FR7, FR11: versions answer side by side. -/
theorem versions_answer_alike : (editions.all fun db => (toAscii db {} (points "B\u00FCcher.de")).toOption == some (points "xn--bcher-kva.de")) = true := by
  decide +kernel

/-! ## IDNA2008 -/

open Idna2008 in
/-- spec 061 FR11: the derived property of RFC 5892 §3, a code point for each of its clauses: exceptions of each kind, unassigned ones, LDH, a joiner, unstable ones by case and by form, ignorable ones,
those of ignorable blocks, conjoining Jamo, letters, and what none of them has. `unicode/idna` looks at all code points through the notes of UTS #46's table. -/
theorem derived_property :
    ([(0xDF, .pvalid), (0xF0B, .pvalid), (0xB7, .contextO), (0x665, .contextO), (0x6F9, .contextO), (0x640, .disallowed), (0x3035, .disallowed), (0x378, .unassigned), (0xFFFF, .disallowed),
      (0x2D, .pvalid), (0x30, .pvalid), (0x7A, .pvalid), (0x41, .disallowed), (0x5F, .disallowed), (0x200C, .contextJ), (0x200D, .contextJ), (0xC4, .disallowed), (0xFB01, .disallowed),
      (0xAD, .disallowed), (0xA0, .disallowed), (0x20D0, .disallowed), (0x1D165, .disallowed), (0x1100, .disallowed), (0xAC00, .pvalid), (0xE4, .pvalid), (0x4E00, .pvalid), (0x2603, .disallowed),
      (0xD800, .disallowed)] : List (Nat × Status)).all (fun (c, s) => status reference c == s) = true := by
  decide +kernel

open Idna2008 in
/-- spec 061 FR11: each rule of the registry (RFC 5892, appendix A.3 to A.9) with a label that has the context, and one that has not. A code point without a rule has none. -/
theorem contextual_rules :
    let rule (before : List Nat) (c : Nat) (behind : List Nat) := rule? reference before behind c
    -- The middle dot between two `l`, and between `l` and `a`; at an end there is no character to look at.
    rule [0x6C] 0xB7 [0x6C] = some true ∧ rule [0x6C] 0xB7 [0x61] = some false ∧ rule [] 0xB7 [0x6C] = some false ∧
    -- The keraia before alpha and before `a`; geresh and gershayim behind alef and behind `a`.
    rule [] 0x375 [0x3B1] = some true ∧ rule [0x3B1] 0x375 [0x61] = some false ∧ rule [0x5D0] 0x5F3 [] = some true ∧ rule [0x61] 0x5F3 [0x5D0] = some false ∧
    rule [0x5D0] 0x5F4 [] = some true ∧ rule [] 0x5F4 [] = some false ∧
    -- The middle dot of Katakana with a Hiragana letter anywhere, and with none.
    rule [0x61] 0x30FB [0x61, 0x3042] = some true ∧ rule [0x61] 0x30FB [0x62] = some false ∧
    -- Digits of both kinds.
    rule [0x661] 0x660 [0x627] = some true ∧ rule [0x661] 0x660 [0x6F0] = some false ∧ rule [0x661] 0x6F0 [] = some false ∧ rule [] 0x6F0 [0x6F1] = some true ∧
    rule [] 0x61 [] = none := by
  decide +kernel

open Idna2008 in
/-- spec 061 FR11: what is looked up by RFC 5891 §5, and each reason for which a label is refused. UTS #46 maps `B` and takes the snowman; here both are refused. A middle dot at a wrong place goes through, for a
lookup asks only whether there is a rule for it. In a Bidi domain name a label in ASCII has to satisfy the Bidi rule too (RFC 5893 §2), also where the other label is in Punycode, and an empty one
for the root has nothing to satisfy. -/
theorem lookup_of_labels :
    let found (domain : List Nat) : List Nat ⊕ Refusal := match lookup reference domain with
      | .ok d => .inl d
      | .error why => .inr why
    found (points "b\u00FCcher.de") = .inl (points "xn--bcher-kva.de") ∧ found (points "bu\u0308cher") = .inl (points "xn--bcher-kva") ∧ found (points "XN--Bcher-KVA.DE") = .inl (points "xn--bcher-kva.DE") ∧
    found (points "a_b") = .inl (points "a_b") ∧ found (points "a\u00B7") = .inl (points "xn--a-gda") ∧
    found (points "xn--u-ccb") = .inr .normalization ∧ found (points "\u00E4b--c") = .inr .hyphens ∧ found (points "\u0308a") = .inr .combiningMark ∧
    found (points "B\u00FCcher") = .inr (.character 0x42) ∧ found (points "\u2603") = .inr (.character 0x2603) ∧ found [0x378] = .inr (.character 0x378) ∧
    found (points "\u00E4\u200D") = .inr (.character 0x200D) ∧ found (points "\u05D0.\u0660a\u05D0") = .inr .bidi ∧
    found (points "0a.\u05D0") = .inr .bidi ∧ found (points "0a.xn--4db") = .inr .bidi ∧ found (points "\u05D0.a-") = .inr .bidi ∧ found (points "0a.b") = .inl (points "0a.b") ∧
    found (points "a.\u05D0.") = .inl (points "a.xn--4db.") ∧
    found (points "xn--0") = .inr .punycode ∧ found (points "xn--a-") = .inr .punycode ∧ found (points "xn--Bcher-kvA") = .inl (points "xn--bcher-kva") := by
  decide +kernel

/-! ## Where the table comes from -/

/-- spec 061 FR11: a code point for each clause of UTS #46 §6: the separators, a control for bidirectional text, the capital sharp s, one whose mapping is refused by step 7, and what is excluded.
`unicode/idna` compares the whole table. -/
theorem table_is_derived :
    [0x2E, 0xFF0E, 0x3002, 0x200E, 0x1E9E, 0xDF, 0x200C, 0xFE12, 0x2488, 0xFFFD, 0xE0041, 0x378, 0xAD, 0x61, 0x41, 0x5F, 0x2FF0, 0x20].all (fun c =>
      derived reference c == (reference.idnaStatus c, if [.mapped, .deviation].contains (reference.idnaStatus c) then some ((reference.idnaMapping c).getD []) else none)) = true ∧
      (derived reference 0xFE12).1 = .disallowed ∧ (firstRow reference 0xFE12).1 = .mapped := by
  decide +kernel

end Unicode.IdnaTest
