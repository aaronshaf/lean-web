//! What the derived properties are derived from, as the headers of their files and the annexes say (spec 061 FR1): each is made here
//! from the others and has to be what the files say.

use anyhow::{Context as _, Result, ensure};

use crate::data::{Data, Mapping, at, is_same_name};
use crate::files::{ALL, CODE_POINTS, Range};
use crate::normalize::Normalizer;
use crate::sequences::{IDNA_2008, STATUSES};

/// Some code points.
#[derive(Clone)]
struct Set(Vec<bool>);

impl Set {
    fn of(ranges: &[Range]) -> Set {
        let mut set = Set(vec![false; CODE_POINTS]);
        ranges.iter().for_each(|(first, last)| set.0[*first as usize..=*last as usize].fill(true));
        set
    }

    fn all() -> Set {
        Set(vec![true; CODE_POINTS])
    }

    fn with(mut self, other: &Set) -> Set {
        self.0.iter_mut().zip(&other.0).for_each(|(own, other)| *own |= other);
        self
    }

    fn without(mut self, other: &Set) -> Set {
        self.0.iter_mut().zip(&other.0).for_each(|(own, other)| *own &= !other);
        self
    }

    fn and(mut self, other: &Set) -> Set {
        self.0.iter_mut().zip(&other.0).for_each(|(own, other)| *own &= other);
        self
    }

    fn has(&self, c: u32) -> bool {
        self.0[c as usize]
    }
}

struct Derivation<'a> {
    data: &'a Data,
}

/// Check every derived property of a version.
pub fn check(data: &Data) -> Result<()> {
    let own = Derivation { data };
    own.core()?;
    own.breaks()?;
    let forms = Normalizer::new(data)?;
    own.normalization(&forms)?;
    own.idna(&forms)?;
    own.brackets()?;
    own.defaults()?;
    own.joining()?;
    own.hangul()
}

impl Derivation<'_> {
    /// The code points with a binary property.
    fn is(&self, short: &str) -> Result<Set> {
        self.matching(short, &[1])
    }

    /// The code points with one of some values.
    fn value(&self, short: &str, names: &[&str]) -> Result<Set> {
        let values: Vec<u32> =
            names.iter().map(|name| self.data.value(short, name)).collect::<Result<_>>()?;
        self.matching(short, &values)
    }

    fn matching(&self, short: &str, values: &[u32]) -> Result<Set> {
        let runs = self.data.runs.get(short).with_context(|| format!("{short} is not read"))?;
        let mut set = Set::of(&[]);
        for (i, (first, value)) in runs.iter().enumerate() {
            if values.contains(value) {
                let end = runs.get(i + 1).map_or(CODE_POINTS, |(next, _)| *next as usize);
                set.0[*first as usize..end].fill(true);
            }
        }
        Ok(set)
    }

    /// The code points that have one of some scripts among their Script_Extensions.
    fn scripts(&self, shorts: &[&str]) -> Result<Set> {
        let own = self.value("sc", shorts)?;
        let is_one = |set: &Vec<String>| set.iter().any(|script| shorts.contains(&&script[..]));
        let sets = (1..).zip(&self.data.scripts[1..]).filter(|(_, set)| is_one(set)).map(|(i, _)| i);
        let listed = self.matching("scx", &sets.collect::<Vec<u32>>())?;
        Ok(listed.with(&own.and(&self.matching("scx", &[0])?)))
    }

    /// A binary property is what was derived for it.
    fn same(&self, short: &str, derived: &Set) -> Result<()> {
        let given = self.is(short)?;
        let differs = (0..CODE_POINTS).find(|c| given.0[*c] != derived.0[*c]);
        ensure!(differs.is_none(), "{short} of U+{:04X} is not what is derived", differs.unwrap_or_default());
        Ok(())
    }

    /// A property has these values, each for these code points, and its default for the others: "In case of conflict, rows higher
    /// in the table have precedence" (UAX #29).
    fn same_values(&self, short: &str, derived: &[(&str, Set)]) -> Result<()> {
        let values: Vec<u32> =
            derived.iter().map(|(name, _)| self.data.value(short, name)).collect::<Result<_>>()?;
        let runs = &self.data.runs[short];
        let name = |value: u32| &self.data.values[short][value as usize].long;
        for (c, i) in (0..).zip(0..CODE_POINTS) {
            let own = derived.iter().zip(&values).find(|((_, set), _)| set.0[i]);
            let value = own.map_or(self.data.defaults[short], |(_, value)| *value);
            let given = at(runs, c);
            ensure!(given == value, "{short} of U+{c:04X} is {} and derived {}", name(given), name(value));
        }
        Ok(())
    }

    /// `DerivedCoreProperties.txt`, by its headers.
    fn core(&self) -> Result<()> {
        let gc = |names: &[&str]| self.value("gc", names);
        self.same("Math", &gc(&["Sm"])?.with(&self.is("OMath")?))?;
        self.same("Lower", &gc(&["Ll"])?.with(&self.is("OLower")?))?;
        self.same("Upper", &gc(&["Lu"])?.with(&self.is("OUpper")?))?;
        let cased = self.is("Lower")?.with(&self.is("Upper")?).with(&gc(&["Lt"])?);
        self.same("Alpha", &cased.clone().with(&gc(&["Lm", "Lo", "Nl"])?).with(&self.is("OAlpha")?))?;
        self.same("Cased", &cased)?;
        let ignorable = self.value("WB", &["MidLetter", "MidNumLet", "Single_Quote"])?;
        self.same("CI", &ignorable.with(&gc(&["Mn", "Me", "Cf", "Lm", "Sk"])?))?;
        let pattern = self.is("Pat_Syn")?.with(&self.is("Pat_WS")?);
        let start = gc(&["Lu", "Ll", "Lt", "Lm", "Lo", "Nl"])?.with(&self.is("OIDS")?).without(&pattern);
        self.same("IDS", &start)?;
        let more = gc(&["Mn", "Mc", "Nd", "Pc"])?.with(&self.is("OIDC")?);
        self.same("IDC", &start.with(&more).without(&pattern))?;
        let ignorable = self.is("ODI")?.with(&gc(&["Cf"])?).with(&self.is("VS")?);
        let visible = Set::of(&[(0xFFF9, 0xFFFB), (0x13430, 0x13440)]).with(&self.is("PCM")?);
        self.same("DI", &ignorable.without(&self.is("WSpace")?).without(&visible))?;
        let extend = gc(&["Me", "Mn"])?.with(&self.is("OGr_Ext")?);
        self.same("Gr_Ext", &extend)?;
        let others = gc(&["Cc", "Cf", "Cs", "Co", "Cn", "Zl", "Zp"])?;
        self.same("Gr_Base", &Set::all().without(&others).without(&extend))
    }

    /// The properties of UAX #29, by its tables 2, 3 and 4, and Indic_Conjunct_Break, by UAX #44. The files "are the normative
    /// property values", and "the lists of characters are illustrative": in two places they are not the same.
    fn breaks(&self) -> Result<()> {
        let gc = |names: &[&str]| self.value("gc", names);
        let lb = |names: &[&str]| self.value("lb", names);
        let one = |c: u32| Set::of(&[(c, c)]);
        let points = |all: &[u32]| Set::of(&all.iter().map(|c| (*c, *c)).collect::<Vec<_>>());
        let (cr, lf, joiner) = (one(0xD), one(0xA), one(0x200D));
        let extend = self.is("Gr_Ext")?.with(&self.is("EMod")?);
        let not_control = points(&[0xD, 0xA, 0x200C, 0x200D]).with(&self.is("PCM")?);
        let unassigned = gc(&["Cn"])?.and(&self.is("DI")?);
        // By table 2 the tag characters are Control, which is above Extend. The file has them as Extend.
        let tags = Set::of(&[(0xE0020, 0xE007F)]);
        let control = gc(&["Zl", "Zp", "Cc", "Cf"])?.with(&unassigned).without(&not_control).without(&tags);
        let prepend = self.value("InSC", &["Consonant_Preceding_Repha", "Consonant_Prefixed"])?;
        let no_marks = Set::of(&[
            (0x102B, 0x102C),
            (0x1038, 0x1038),
            (0x1062, 0x1064),
            (0x1067, 0x106D),
            (0x1083, 0x1083),
            (0x1087, 0x108C),
            (0x108F, 0x108F),
            (0x109A, 0x109C),
            (0x1A61, 0x1A61),
            (0x1A63, 0x1A64),
            (0xAA7B, 0xAA7B),
            (0xAA7D, 0xAA7D),
            (0x11720, 0x11721),
        ]);
        let marks = gc(&["Mc"])?.with(&points(&[0xE33, 0xEB3])).without(&extend).without(&no_marks);
        let vowels = self.value("hst", &["V"])?.with(&Set::of(&[(0x16D63, 0x16D63), (0x16D67, 0x16D6A)]));
        self.same_values(
            "GCB",
            &[
                ("CR", cr.clone()),
                ("LF", lf.clone()),
                ("Control", control),
                ("Extend", extend.clone()),
                ("ZWJ", joiner.clone()),
                ("Regional_Indicator", self.is("RI")?),
                ("Prepend", prepend.with(&self.is("PCM")?)),
                ("SpacingMark", marks.without(&vowels)),
                ("L", self.value("hst", &["L"])?),
                ("V", vowels),
                ("T", self.value("hst", &["T"])?),
                ("LV", self.value("hst", &["LV"])?),
                ("LVT", self.value("hst", &["LVT"])?),
            ],
        )?;
        self.words(&extend)?;
        self.sentences()?;
        let virama = self.scripts(&["Bali", "Beng", "Deva", "Gujr", "Java", "Mlym", "Orya", "Telu"])?;
        let stacker = self.scripts(&[
            "Cakm", "Diak", "Kawi", "Khar", "Khmr", "Lana", "Mtei", "Mymr", "Soyo", "Sund", "Tutg", "Zanb",
        ])?;
        let linking = virama.with(&stacker);
        // Consonant_With_Stacker came into the rule with a later version of UAX #44: all of its characters are linkers, or none is.
        let with_stacker = linking.clone().and(&self.value("InSC", &["Consonant_With_Stacker"])?);
        let mut linker = linking.clone().and(&self.value("InSC", &["Virama", "Invisible_Stacker"])?);
        if with_stacker.clone().and(&self.value("InCB", &["Linker"])?).0.contains(&true) {
            linker = linker.with(&with_stacker);
        }
        let consonant = linking
            .and(&self.value("InSC", &["Consonant"])?)
            .with(&stacker.and(&self.value("InSC", &["Vowel_Independent"])?))
            .with(&Set::of(&[(0x1B0B, 0x1B0C)]));
        let extend = self.value("GCB", &["Extend", "ZWJ"])?;
        let extend = extend.without(&linker).without(&consonant).without(&one(0x200C));
        self.same_values("InCB", &[("Linker", linker), ("Consonant", consonant), ("Extend", extend)])?;
        // What a line of `DerivedLineBreak.txt` does not say is by its defaults; those are read as they are there.
        ensure!(lb(&["XX"])?.has(0x378), "U+0378 has a class for line breaks");
        Ok(())
    }

    /// Word_Break, by table 3 of UAX #29.
    fn words(&self, extend: &Set) -> Result<()> {
        let gc = |names: &[&str]| self.value("gc", names);
        let points = |all: &[u32]| Set::of(&all.iter().map(|c| (*c, *c)).collect::<Vec<_>>());
        let extend = extend.clone().with(&gc(&["Mc"])?).without(&points(&[0x200D]));
        let kana = [(0x3031, 0x3035), (0x309B, 0x309C), (0x30A0, 0x30A0), (0x30FC, 0x30FC), (0xFF70, 0xFF70)];
        let katakana = self.value("sc", &["Kana"])?.with(&Set::of(&kana));
        let hebrew = self.value("sc", &["Hebr"])?.and(&gc(&["Lo"])?);
        let letters = Set::of(&[
            (0xB8, 0xB8),
            (0x2C2, 0x2C5),
            (0x2D2, 0x2D7),
            (0x2DE, 0x2DF),
            (0x2E5, 0x2EB),
            (0x2ED, 0x2ED),
            (0x2EF, 0x2FF),
            (0x55A, 0x55C),
            (0x55E, 0x55E),
            (0x58A, 0x58A),
            (0x5F3, 0x5F3),
            (0x70F, 0x70F),
            (0xA708, 0xA716),
            (0xA720, 0xA721),
            (0xA789, 0xA78A),
            (0xAB5B, 0xAB5B),
        ]);
        let not_letters = self
            .is("Ideo")?
            .with(&katakana)
            .with(&self.value("lb", &["SA"])?)
            .with(&self.value("sc", &["Hira"])?)
            .with(&extend)
            .with(&hebrew);
        let format =
            gc(&["Cf"])?.without(&Set::of(&[(0x200B, 0x200D)])).without(&self.value("GCB", &["Prepend"])?);
        let numbers = self.value("lb", &["IS"])?.with(&points(&[0x66C, 0xFE50, 0xFE54, 0xFF0C, 0xFF1B]));
        self.same_values(
            "WB",
            &[
                ("CR", points(&[0xD])),
                ("LF", points(&[0xA])),
                ("Newline", points(&[0xB, 0xC, 0x85, 0x2028, 0x2029])),
                ("Extend", extend),
                ("ZWJ", points(&[0x200D])),
                ("Regional_Indicator", self.is("RI")?),
                ("Format", format),
                ("Katakana", katakana),
                ("Hebrew_Letter", hebrew),
                ("ALetter", self.is("Alpha")?.with(&letters).without(&not_letters)),
                ("Single_Quote", points(&[0x27])),
                ("Double_Quote", points(&[0x22])),
                ("MidNumLet", points(&[0x2E, 0x2018, 0x2019, 0x2024, 0xFE52, 0xFF07, 0xFF0E])),
                ("MidLetter", points(&[0x3A, 0xB7, 0x387, 0x55F, 0x5F4, 0x2027, 0xFE13, 0xFE55, 0xFF1A])),
                ("MidNum", numbers.without(&points(&[0x3A, 0xFE13, 0x2E, 0xB7, 0x387]))),
                ("Numeric", self.value("lb", &["NU"])?.with(&gc(&["Nd"])?).without(&points(&[0x66C]))),
                ("ExtendNumLet", gc(&["Pc"])?.with(&points(&[0x202F]))),
                ("WSegSpace", gc(&["Zs"])?.without(&self.value("lb", &["GL"])?)),
            ],
        )
    }

    /// Sentence_Break, by table 4 of UAX #29. There Numeric is "Line_Break = Numeric" and below Format; in the file it is above
    /// Format, and has every decimal digit.
    fn sentences(&self) -> Result<()> {
        let gc = |names: &[&str]| self.value("gc", names);
        let points = |all: &[u32]| Set::of(&all.iter().map(|c| (*c, *c)).collect::<Vec<_>>());
        let extend = self.is("Gr_Ext")?.with(&points(&[0x200D])).with(&gc(&["Mc"])?);
        let separators = points(&[0x85, 0x2028, 0x2029]);
        let ends = separators.clone().with(&points(&[0xD, 0xA]));
        let georgian = Set::of(&[(0x10D0, 0x10FA), (0x10FD, 0x10FF)]);
        let lower = self.is("Lower")?.without(&self.is("Gr_Ext")?).without(&georgian);
        let georgian = Set::of(&[(0x1C90, 0x1CBA), (0x1CBD, 0x1CBF)]);
        let upper = gc(&["Lt"])?.with(&self.is("Upper")?).without(&georgian);
        let letters = self.is("Alpha")?.with(&points(&[0xA0, 0x5F3]));
        let letters = letters.without(&lower).without(&upper).without(&extend);
        let full_stops = points(&[0x2E, 0x2024, 0xFE52, 0xFF0E]);
        let terminals = self.is("STerm")?.without(&full_stops);
        let continues = Set::of(&[
            (0x2C, 0x2D),
            (0x3A, 0x3B),
            (0x37E, 0x37E),
            (0x55D, 0x55D),
            (0x60C, 0x60D),
            (0x7F8, 0x7F8),
            (0x1802, 0x1802),
            (0x1808, 0x1808),
            (0x2013, 0x2014),
            (0x3001, 0x3001),
            (0xFE10, 0xFE11),
            (0xFE13, 0xFE14),
            (0xFE31, 0xFE32),
            (0xFE50, 0xFE51),
            (0xFE54, 0xFE55),
            (0xFE58, 0xFE58),
            (0xFE63, 0xFE63),
            (0xFF0C, 0xFF0D),
            (0xFF1A, 0xFF1B),
            (0xFF64, 0xFF64),
        ]);
        let closes = gc(&["Ps", "Pe"])?.with(&self.value("lb", &["QU"])?);
        let closes = closes.without(&points(&[0x5F3])).without(&full_stops).without(&terminals);
        self.same_values(
            "SB",
            &[
                ("CR", points(&[0xD])),
                ("LF", points(&[0xA])),
                ("Extend", extend),
                ("Sep", separators),
                ("Numeric", self.value("lb", &["NU"])?.with(&gc(&["Nd"])?)),
                ("Format", gc(&["Cf"])?.without(&points(&[0x200C, 0x200D]))),
                ("Sp", self.is("WSpace")?.without(&ends)),
                ("Lower", lower),
                ("Upper", upper),
                ("OLetter", letters),
                ("ATerm", full_stops),
                ("SContinue", continues),
                ("STerm", terminals),
                ("Close", closes),
            ],
        )
    }

    /// `DerivedNormalizationProps.txt`, and what of `DerivedCoreProperties.txt` depends on normalization.
    fn normalization(&self, forms: &Normalizer) -> Result<()> {
        self.same("Comp_Ex", &Set::of(&forms.excluded.iter().map(|c| (*c, *c)).collect::<Vec<_>>()))?;
        let seconds = Set::of(&forms.seconds().iter().map(|c| (*c, *c)).collect::<Vec<_>>());
        for (short, is_compatible, is_composed) in [
            ("NFD_QC", false, false),
            ("NFC_QC", false, true),
            ("NFKD_QC", true, false),
            ("NFKC_QC", true, true),
        ] {
            let mut no = Set::of(&[]);
            for c in (0..0x11_0000).filter(|c| !forms.is_inert(*c)) {
                no.0[c as usize] = forms.normalize(&[c], is_compatible, is_composed) != [c];
            }
            // A character can change after others when its decomposition begins with one that composes with what is before it: "the
            // relevant characters with canonical decomposition mappings have NFC_Quick_Check=Maybe" (UAX #15 §9).
            let mut maybe = seconds.clone();
            for c in (0..0x11_0000).filter(|c| !forms.is_inert(*c)) {
                maybe.0[c as usize] |= seconds.has(forms.normalize(&[c], false, false)[0]);
            }
            let maybe = maybe.without(&no);
            let yes = Set::all().without(&no);
            let derived = match is_composed {
                true => vec![("Yes", yes.without(&maybe)), ("No", no), ("Maybe", maybe)],
                false => vec![("Yes", yes), ("No", no)],
            };
            self.same_values(short, &derived)?;
        }
        self.cases(forms)?;
        self.foldings(forms)?;
        // "ID_Start modified for closure under NFKx": a character stays when it is an identifier in each form (UAX #31 §5.1).
        let (start, next) = (self.is("IDS")?, self.is("IDC")?);
        let is_closed = |c: u32, first: &Set| {
            [(false, false), (false, true), (true, false), (true, true)].iter().all(
                |(compatible, composed)| {
                    let text = forms.normalize(&[c], *compatible, *composed);
                    first.has(text[0]) && text[1..].iter().all(|c| next.has(*c))
                },
            )
        };
        let mut closed = (start.clone(), next.clone());
        for c in (0..0x11_0000).filter(|c| !forms.is_inert(*c)) {
            closed.0.0[c as usize] = start.has(c) && is_closed(c, &start);
            closed.1.0[c as usize] = next.has(c) && is_closed(c, &next);
        }
        self.same("XIDS", &closed.0)?;
        self.same("XIDC", &closed.1)
    }

    /// The properties about what a case mapping changes: "toLowercase(toNFD(X)) != toNFD(X)".
    fn cases(&self, forms: &Normalizer) -> Result<()> {
        let mapped = |mapping: &Mapping, c: u32| mapping.get(&c).cloned().unwrap_or_else(|| vec![c]);
        let cased = self.is("Cased")?;
        let [lower, upper, title, fold] = ["lc", "uc", "tc", "cf"].map(|short| &self.data.mappings[short]);
        let each = |mapping: &Mapping, text: &[u32]| -> Vec<u32> {
            text.iter().flat_map(|c| mapped(mapping, *c)).collect()
        };
        // "find the first cased character F following the word boundary … map F to Titlecase_Mapping(F); then map all characters C
        // between F and the following word boundary to Lowercase_Mapping(C)" (R3). One character is one word.
        let titled = |text: &[u32]| -> Vec<u32> {
            let first = text.iter().position(|c| cased.has(*c)).unwrap_or(text.len());
            let mut out = text[..first].to_vec();
            if let Some((c, rest)) = text[first..].split_first() {
                out.extend(mapped(title, *c));
                out.extend(each(lower, rest));
            }
            out
        };
        let mut found = ["CWL", "CWU", "CWT", "CWCF"].map(|short| (short, Set::of(&[])));
        for c in 0..0x11_0000 {
            let text = if forms.is_inert(c) { vec![c] } else { forms.normalize(&[c], false, false) };
            let results = [each(lower, &text), each(upper, &text), titled(&text), each(fold, &text)];
            for ((_, set), result) in found.iter_mut().zip(results) {
                set.0[c as usize] = result != text;
            }
        }
        for (short, set) in &found {
            self.same(short, set)?;
        }
        let [(_, lowered), (_, uppered), (_, titled), _] = found;
        self.same("CWCM", &lowered.with(&uppered).with(&titled))
    }

    /// NFKC_Casefold and NFKC_Simple_Casefold: "applying NFKC, CaseFolding, and removal of Default_Ignorable_Code_Points … repeated
    /// until a stable result is produced".
    fn foldings(&self, forms: &Normalizer) -> Result<()> {
        let ignorable = self.is("DI")?;
        for (short, fold) in [("NFKC_CF", "cf"), ("NFKC_SCF", "scf")] {
            let (given, fold) = (&self.data.mappings[short], &self.data.mappings[fold]);
            let mut changed = Set::of(&[]);
            for c in 0..0x11_0000 {
                let mut text = vec![c];
                loop {
                    let next = forms.normalize(&text, true, true);
                    let next = next.iter().flat_map(|c| fold.get(c).cloned().unwrap_or_else(|| vec![*c]));
                    let next: Vec<u32> = next.filter(|c| !ignorable.has(*c)).collect();
                    if next == text {
                        break;
                    }
                    text = next;
                }
                // What the last folding takes apart is put together again, which the words above the mapping do not say. The file has it
                // so for 26 characters, such as U+01F0 (docs/spec-issues/nfkc-casefold-of-composites.md).
                let text = forms.normalize(&text, true, true);
                changed.0[c as usize] = text != [c];
                let own = given.get(&c).cloned().unwrap_or_else(|| vec![c]);
                ensure!(own == text, "{short} of U+{c:04X} is {own:04X?} and derived {text:04X?}");
            }
            if short == "NFKC_CF" {
                self.same("CWKCF", &changed)?;
            }
        }
        Ok(())
    }

    /// The statuses and mappings of `IdnaMappingTable.txt`, by the steps of UTS #46 §6.
    fn idna(&self, forms: &Normalizer) -> Result<()> {
        let one = |c: u32| Set::of(&[(c, c)]);
        // Step 1: "Map label separator characters to U+002E", "all Bidi_Control characters to themselves", "U+1E9E … to U+00DF", and
        // "each other character to its NFKC_Casefold value".
        let separators = [0x2E, 0xFF0E, 0x3002, 0xFF61];
        let controls = self.is("Bidi_C")?;
        let folded = &self.data.mappings["NFKC_CF"];
        let base = |c: u32| match c {
            _ if separators.contains(&c) => vec![0x2E],
            _ if controls.has(c) => vec![c],
            0x1E9E => vec![0xDF],
            _ => folded.get(&c).cloned().unwrap_or_else(|| vec![c]),
        };
        // Step 2, table 3.
        let removed = self.value("gc", &["Cn", "Cc", "Co", "Cf", "Cs", "Zl", "Zp", "Zs"])?;
        let operators = self.is("IDSU")?.with(&self.is("IDSB")?).with(&self.is("IDST")?);
        let valid =
            Set::all().without(&self.is("CWKCF")?).with(&one(0xDF)).without(&removed).without(&operators);
        let valid = valid.with(&Set::of(&[(0, 0x7F)])).without(&one(0x2E));
        // Steps 3 and 4.
        let excluded = Set::of(&[(0xFFFC, 0xFFFD), (0xE0001, 0xE007F)]).with(&self.value("gc", &["Cn"])?);
        let deviations = [0xDF, 0x3C2, 0x200C, 0x200D];
        // Step 6: the first of its clauses that a code point is in.
        let number = |status: &str| STATUSES.iter().position(|known| *known == status).unwrap_or_default();
        let mut found = Vec::with_capacity(CODE_POINTS);
        for c in ALL.0..=ALL.1 {
            let to = base(c);
            found.push(match c {
                _ if deviations.contains(&c) => number("deviation"),
                _ if excluded.has(c) => number("disallowed"),
                _ if !separators.contains(&c) && !to.iter().all(|c| valid.has(*c)) => number("disallowed"),
                _ if to.is_empty() => number("ignored"),
                _ if to == [c] => number("valid"),
                _ => number("mapped"),
            });
        }
        // Step 7: "Iterate through the set of characters with a Status of mapped. Any whose mapping values are not wholly in the union
        // of the valid set and the deviation set, make disallowed. Recursively apply these actions until there are no more Status
        // changes." Once is enough: this changes no character that is valid or a deviation, and what it asks is only about those.
        let is_good =
            |found: &[usize], c: &u32| [number("valid"), number("deviation")].contains(&found[*c as usize]);
        let changed: Vec<u32> = (ALL.0..=ALL.1)
            .filter(|c| {
                found[*c as usize] == number("mapped") && !base(*c).iter().all(|c| is_good(&found, c))
            })
            .collect();
        changed.iter().for_each(|c| found[*c as usize] = number("disallowed"));
        for c in ALL.0..=ALL.1 {
            let given = at(&self.data.idna.runs, c) as usize;
            let (status, says) = (given % STATUSES.len(), IDNA_2008[given / STATUSES.len()]);
            let own = found[c as usize];
            ensure!(status == own, "U+{c:04X} is {} and derived {}", STATUSES[status], STATUSES[own]);
            let has_mapping = ["mapped", "deviation"].contains(&STATUSES[own]);
            let given = self.data.idna.mappings.get(&c);
            ensure!(
                given == has_mapping.then(|| base(c)).as_ref(),
                "the mapping of U+{c:04X} is {given:04X?}"
            );
            // "NV8 is only present if the Status is valid but the character is excluded by IDNA2008 from all domain names for all
            // versions of Unicode. XV8 is present when the character is excluded by IDNA2008 for the current version" (§5). That one
            // is U+19DA, whose General_Category changed after Unicode 5.2 (RFC 6452 §2).
            let is_excluded = STATUSES[own] == "valid" && !self.is_of_idna_2008(c, forms)?;
            let derived = match c {
                // The full stop is between labels and in none, and the file has no note at it.
                _ if !is_excluded || c == 0x2E => "",
                0x19DA => "XV8",
                _ => "NV8",
            };
            ensure!(says == derived, "IDNA2008 has U+{c:04X} as `{says}` and derived `{derived}`");
        }
        Ok(())
    }

    /// Whether the derived property of RFC 5892 is PVALID, CONTEXTJ or CONTEXTO: its rules (§3) in their order.
    fn is_of_idna_2008(&self, c: u32, forms: &Normalizer) -> Result<bool> {
        let gc = |names: &[&str]| -> Result<bool> {
            let own = &self.data.values["gc"][at(&self.data.runs["gc"], c) as usize].short;
            Ok(names.contains(&&own[..]))
        };
        // Exceptions (F). Of these the ones that are PVALID or CONTEXTO, and then those that are DISALLOWED.
        if [0xB7, 0xDF, 0x375, 0x3C2, 0x5F3, 0x5F4, 0x6FD, 0x6FE, 0xF0B, 0x3007, 0x30FB].contains(&c)
            || (0x660..=0x669).contains(&c)
            || (0x6F0..=0x6F9).contains(&c)
        {
            return Ok(true);
        }
        if [0x640, 0x7FA, 0x302E, 0x302F, 0x303B].contains(&c) || (0x3031..=0x3035).contains(&c) {
            return Ok(false);
        }
        // LDH (E) and JoinControl (H). Unassigned (J) is no valid character of UTS #46.
        let is_ldh = c == 0x2D || (0x30..=0x39).contains(&c) || (0x61..=0x7A).contains(&c);
        if is_ldh || self.data.has("Join_C", "", c)? {
            return Ok(true);
        }
        // Unstable (B): "toNFKC(toCaseFold(toNFKC(cp))) != cp".
        let fold = &self.data.mappings["cf"];
        if !forms.is_inert(c) || fold.contains_key(&c) {
            let text = forms.normalize(&[c], true, true);
            let text: Vec<u32> =
                text.iter().flat_map(|c| fold.get(c).cloned().unwrap_or_else(|| vec![*c])).collect();
            if forms.normalize(&text, true, true) != [c] {
                return Ok(false);
            }
        }
        // IgnorableProperties (C), IgnorableBlocks (D) and OldHangulJamo (I).
        for property in ["DI", "WSpace", "NChar"] {
            if self.data.has(property, "", c)? {
                return Ok(false);
            }
        }
        let blocks =
            ["Combining Diacritical Marks for Symbols", "Musical Symbols", "Ancient Greek Musical Notation"];
        let block = &self.data.values["blk"][at(&self.data.runs["blk"], c) as usize].long;
        if blocks.iter().any(|known| is_same_name(known, block)) {
            return Ok(false);
        }
        for jamo in ["L", "V", "T"] {
            if self.data.has("hst", jamo, c)? {
                return Ok(false);
            }
        }
        // LetterDigits (A).
        gc(&["Ll", "Lu", "Lo", "Nd", "Lm", "Mn", "Mc"])
    }

    /// Bidi_Paired_Bracket and its type: "two characters, A and B, form a bracket pair if A has gc=Ps and B has gc=Pe, both have bc=ON
    /// and Bidi_M=Y, and bmg of A is B" (`BidiBrackets.txt`).
    fn brackets(&self) -> Result<()> {
        let mirrored = self.value("bc", &["ON"])?.and(&self.is("Bidi_M")?);
        let (open, close) = (self.value("gc", &["Ps"])?, self.value("gc", &["Pe"])?);
        let (mut pairs, mut kinds) = (Mapping::new(), [("Open", Set::of(&[])), ("Close", Set::of(&[]))]);
        for (a, to) in &self.data.mappings["bmg"] {
            let b = to[0];
            if open.has(*a) && close.has(b) && mirrored.has(*a) && mirrored.has(b) {
                pairs.extend([(*a, vec![b]), (b, vec![*a])]);
                kinds[0].1.0[*a as usize] = true;
                kinds[1].1.0[b as usize] = true;
            }
        }
        let given = &self.data.mappings["bpb"];
        let differs = pairs.keys().chain(given.keys()).find(|c| pairs.get(c) != given.get(c));
        ensure!(differs.is_none(), "bpb of U+{:04X} is not what is derived", differs.unwrap_or(&0));
        self.same_values("bpt", &kinds)
    }

    /// What is not assigned and has another value than most, where no line with "@missing" says so. Of Vertical_Orientation the comments
    /// of its file say "all unassigned code points default to U" in some ranges, and Extended_Pictographic "defaults to Y (= True) for
    /// unassigned code points in blocks in the ranges U+1F000..U+1FAFF and U+1FC00..U+1FFFD" (UAX #44 §4.2.9.1).
    fn defaults(&self) -> Result<()> {
        let unassigned = self.value("gc", &["Cn"])?;
        ensure!(
            !self.data.upright.is_empty(),
            "no default of Vertical_Orientation in the comments of its file"
        );
        for (short, names, ranges) in [
            ("vo", &["U"][..], &self.data.upright[..]),
            ("ExtPict", &[][..], &[(0x1F000, 0x1FAFF), (0x1FC00, 0x1FFFD)][..]),
        ] {
            let given = if names.is_empty() { self.is(short)? } else { self.value(short, names)? };
            let (given, derived) = (given.and(&unassigned), Set::of(ranges).and(&unassigned));
            let differs = (0..CODE_POINTS).find(|c| given.0[*c] != derived.0[*c]);
            ensure!(differs.is_none(), "{short} of U+{:04X} is no default", differs.unwrap_or_default());
        }
        Ok(())
    }

    /// Joining_Type and Joining_Group: what `ArabicShaping.txt` has, and "Those that are not explicitly listed and that are of
    /// General_Category Mn, Me, or Cf are Joining_Type=T".
    fn joining(&self) -> Result<()> {
        let mut transparent = self.value("gc", &["Mn", "Me", "Cf"])?;
        for (c, kind, group) in &self.data.shaping {
            transparent.0[*c as usize] = false;
            ensure!(self.data.has("jt", kind, *c)?, "jt of U+{c:04X} is not {kind}");
            let same = |known: &String| is_same_name(known, group);
            let own = &self.data.values["jg"][at(&self.data.runs["jg"], *c) as usize];
            ensure!(own.names.iter().any(same), "jg of U+{c:04X} is {} and not {group}", own.long);
        }
        let listed = Set::of(&self.data.shaping.iter().map(|(c, ..)| (*c, *c)).collect::<Vec<_>>());
        for (short, default, derived) in [("jt", "U", transparent), ("jg", "No_Joining_Group", Set::of(&[]))]
        {
            let given = Set::all().without(&self.value(short, &[default])?).without(&listed);
            let differs = (0..CODE_POINTS).find(|c| given.0[*c] != derived.0[*c]);
            ensure!(
                differs.is_none(),
                "{short} of U+{:04X} is not what is derived",
                differs.unwrap_or_default()
            );
        }
        Ok(())
    }

    /// Hangul_Syllable_Type of the syllables, by their arithmetic (chapter 3, §3.12).
    fn hangul(&self) -> Result<()> {
        let (with, without) = (self.value("hst", &["LVT"])?, self.value("hst", &["LV"])?);
        for c in 0..0x11_0000 {
            let is_syllable = (0xAC00..0xAC00 + 19 * 21 * 28).contains(&c);
            let has_trail = is_syllable && (c - 0xAC00) % 28 != 0;
            ensure!(
                with.has(c) == has_trail && without.has(c) == (is_syllable && !has_trail),
                "hst of U+{c:04X} is not what is derived"
            );
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A version with a letter of each kind, a mark and a sign, and all that `Derivation::core` reads.
    const CORE: &str = "gc: Cn | Lu 41 | Ll 61 | Lt 1C5 | Lm 2B0 | Lo AA | Nl 2160 | Mn 300 | Me 488 | Mc 903 | Nd 30 | Pc 5F | Sm 2B |\
        Sk 5E | Cf AD FFF9 600 | Cc 0..1F | Cs D800..DFFF | Co E000 | Zl 2028 | Zp 2029 | Zs 20\n\
        WB: Other | MidLetter 3A | MidNumLet 2E | Single_Quote 27\n OMath= 5E\n Math= 2B 5E\n OLower= AA\n Lower= 61 AA\n OUpper= 2160\n\
        Upper= 41 2160\n OAlpha= 903\n Alpha= 41 61 1C5 2B0 AA 2160 903\n Cased= 41 61 1C5 AA 2160\n\
        CI= 3A 2E 27 300 488 AD FFF9 600 2B0 5E\n Pat_Syn= 2160\n Pat_WS= 20\n OIDS=\n IDS= 41 61 1C5 2B0 AA\n OIDC= B7\n\
        IDC= 41 61 1C5 2B0 AA 300 903 30 5F B7\n ODI= 34F\n VS= FE00\n WSpace= 20\n PCM= 600\n DI= 34F FE00 AD\n OGr_Ext= 200C\n\
        Gr_Ext= 300 488 200C\n Gr_Base= 41 61 1C5 2B0 AA 2160 903 30 5F 2B 5E 20";

    /// spec 061 FR1: each core property is what its header says: one code point too many is refused, and one too few.
    #[test]
    fn derived_values_are_what_the_others_make_of_them() {
        let check = |text: &str| Derivation { data: &Data::of(text) }.core();
        check(CORE).unwrap();
        for property in
            ["Math", "Lower", "Upper", "Alpha", "Cased", "CI", "IDS", "IDC", "DI", "Gr_Ext", "Gr_Base"]
        {
            let line =
                CORE.lines().map(str::trim).find(|line| line.starts_with(&format!("{property}="))).unwrap();
            let without = line.rsplit_once(' ').unwrap().0;
            for other in [format!("{line} 10FFFF"), without.to_string()] {
                let lines = CORE.lines().map(str::trim).map(|own| if own == line { &other } else { own });
                let error = check(&lines.collect::<Vec<_>>().join("\n")).unwrap_err().to_string();
                assert!(error.starts_with(&format!("{property} of U+")), "{property}: {error}");
            }
        }
        // And the other way round: what it is made of is another value.
        for (from, to, why) in [
            ("| Ll 61 |", "| Ll |", "Lower of U+0061"),
            ("OIDC= B7", "OIDC=", "IDC of U+00B7"),
            ("Pat_Syn= 2160", "Pat_Syn=", "IDS of U+2160"),
            ("PCM= 600", "PCM=", "DI of U+0600"),
        ] {
            assert!(CORE.contains(from), "{from}");
            let error = check(&CORE.replace(from, to)).unwrap_err().to_string();
            assert!(error.contains(why), "{error}");
        }
    }

    /// spec 061 FR1: of two rows of a table that a code point is in, the higher one decides, and what is in none has the default.
    #[test]
    fn rows_higher_in_a_table_have_precedence() {
        let check = |given: &str| {
            let data = Data::of(&format!("SB: Other | Sep 85 | {given}"));
            let rows = [("Sep", Set::of(&[(0x85, 0x85)])), ("Close", Set::of(&[(0x84, 0x86)]))];
            Derivation { data: &data }.same_values("SB", &rows).map_err(|why| why.to_string())
        };
        check("Close 84 86").unwrap();
        assert_eq!(check("Close 84").unwrap_err(), "SB of U+0086 is Other and derived Close");
        assert_eq!(check("Close 84 86 87").unwrap_err(), "SB of U+0087 is Close and derived Other");
    }

    /// spec 061 FR1: brackets come in pairs that mirror each other, and only those of the classes that the file names.
    #[test]
    fn brackets_are_pairs_that_mirror_each_other() {
        const PAIRS: &str = "gc: Cn | Ps 28 5B | Pe 29 5D | Pi AB | Pf BB\n bc: L | ON 28 29 5B 5D AB BB\n\
            Bidi_M= 28 29 5B 5D AB BB\n bmg> 28 29 | 29 28 | 5B 5D | 5D 5B | AB BB | BB AB\n\
            bpb> 28 29 | 29 28 | 5B 5D | 5D 5B\n bpt: None | Open 28 5B | Close 29 5D";
        let check = |text: &str| Derivation { data: &Data::of(text) }.brackets();
        check(PAIRS).unwrap();
        for (from, to) in [
            ("| Ps 28 5B", "| Ps 28"),
            ("| ON 28 29", "| ON 28"),
            ("bpb> 28 29", "bpb> 28 5D"),
            ("bpb> 28 29 |", "bpb> AB BB | 28 29 |"),
            ("Open 28 5B", "Open 28 29 5B"),
        ] {
            let other =
                PAIRS.replacen(from, to, 1).replace("Open 28 29 5B | Close 29", "Open 28 29 5B | Close");
            assert!(PAIRS.contains(from) && check(&other).is_err(), "{to}");
        }
    }

    /// spec 061 FR1: a character without a line in `ArabicShaping.txt` joins as its category says.
    #[test]
    fn marks_without_a_line_are_transparent() {
        let check = |types: &str, groups: &str| {
            let mut data = Data::of(&format!(
                "gc: Cn | Mn 64B | Me 488 | Lo 628 | Cf 200D 200E\n jt: U | {types}\n jg: {groups}"
            ));
            data.shaping =
                vec![(0x628, "D".into(), "BEH".into()), (0x200D, "C".into(), "No_Joining_Group".into())];
            Derivation { data: &data }.joining()
        };
        let groups = "No_Joining_Group | Beh 628";
        check("T 64B 488 200E | D 628 | C 200D", groups).unwrap();
        for types in [
            "T 64B 488 | D 628 | C 200D",
            "T 64B 488 200D 200E | D 628 | C",
            "T 64B 488 200E | D 628 629 | C 200D",
        ] {
            assert!(check(types, groups).is_err(), "{types}");
        }
        assert!(check("T 64B 488 200E | D 628 | C 200D", "No_Joining_Group | Beh").is_err());
    }

    /// spec 061 FR1: the type of a Hangul syllable is its arithmetic, whose first and last ones are these.
    #[test]
    fn syllables_have_their_type_by_arithmetic() {
        let all =
            |first: u32| (first..0xD7A4).step_by(28).map(|c| format!("{c:X}")).collect::<Vec<_>>().join(" ");
        let between: Vec<String> =
            (0xAC01..0xD7A4).step_by(28).map(|c: u32| format!("{c:X}..{:X}", c + 26)).collect();
        let check = |lv: &str, lvt: &str| {
            Derivation { data: &Data::of(&format!("hst: NA | LV {lv} | LVT {lvt}")) }.hangul()
        };
        check(&all(0xAC00), &between.join(" ")).unwrap();
        assert!(check(&all(0xAC1C), &between.join(" ")).is_err());
        assert!(check(&all(0xAC00), &format!("{} D7A4", between.join(" "))).is_err());
    }
}
