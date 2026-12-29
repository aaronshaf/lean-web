//! The normalization forms (the Unicode Standard, chapter 3, §3.11 and §3.12), for what is derived from them.

use std::collections::BTreeMap;

use anyhow::Result;

use crate::data::{Data, at};

/// Hangul's arithmetic (§3.12): the first syllable, leading consonant, vowel and what is before the first trailing consonant, and
/// how many of the latter three there are.
const S: u32 = 0xAC00;
const L: u32 = 0x1100;
const V: u32 = 0x1161;
const T: u32 = 0x11A7;
const LS: u32 = 19;
const VS: u32 = 21;
const TS: u32 = 28;

pub struct Normalizer {
    /// Each mapping, and whether it is a canonical one.
    mappings: BTreeMap<u32, (bool, Vec<u32>)>,
    classes: BTreeMap<u32, u8>,
    /// The primary composites but for Hangul syllables, by what they are decomposed to (D114).
    pub composites: BTreeMap<(u32, u32), u32>,
    /// "Composition Exclusions + Singletons + Non-Starter Decompositions" (DerivedNormalizationProps.txt).
    pub excluded: Vec<u32>,
}

impl Normalizer {
    pub fn new(data: &Data) -> Result<Normalizer> {
        let canonical = data.value("dt", "Canonical")?;
        let mut classes = BTreeMap::new();
        for (i, (first, value)) in data.runs["ccc"].iter().enumerate() {
            let class: u8 = data.values["ccc"][*value as usize].names[0].parse()?;
            let end = data.runs["ccc"].get(i + 1).map_or(0x11_0000, |(next, _)| *next);
            if class != 0 {
                classes.extend((*first..end).map(|c| (c, class)));
            }
        }
        let mappings: BTreeMap<u32, (bool, Vec<u32>)> = data.mappings["dm"]
            .iter()
            .map(|(c, to)| (*c, (at(&data.runs["dt"], *c) == canonical, to.clone())))
            .collect();
        let is_starter = |c: u32| !classes.contains_key(&c);
        let mut composites = BTreeMap::new();
        let mut excluded = Vec::new();
        for (c, (_, to)) in mappings.iter().filter(|(_, (is_canonical, _))| *is_canonical) {
            match to[..] {
                [first, second] if is_starter(*c) && is_starter(first) && at(&data.runs["CE"], *c) == 0 => {
                    composites.insert((first, second), *c);
                }
                _ => excluded.push(*c),
            }
        }
        Ok(Normalizer { mappings, classes, composites, excluded })
    }

    fn class(&self, c: u32) -> u8 {
        self.classes.get(&c).copied().unwrap_or(0)
    }

    /// Whether a character can come after another one in a primary composite.
    pub fn seconds(&self) -> Vec<u32> {
        let hangul = (V..V + VS).chain(T + 1..T + TS);
        self.composites.keys().map(|(_, second)| *second).chain(hangul).collect()
    }

    /// Whether no form changes a character by itself.
    pub fn is_inert(&self, c: u32) -> bool {
        !self.mappings.contains_key(&c) && !(S..S + LS * VS * TS).contains(&c)
    }

    fn decompose(&self, c: u32, is_compatible: bool, out: &mut Vec<u32>) {
        if (S..S + LS * VS * TS).contains(&c) {
            let i = c - S;
            out.extend([L + i / (VS * TS), V + i % (VS * TS) / TS]);
            out.extend((!i.is_multiple_of(TS)).then_some(T + i % TS));
            return;
        }
        match self.mappings.get(&c) {
            Some((is_canonical, to)) if *is_canonical || is_compatible => {
                to.iter().for_each(|c| self.decompose(*c, is_compatible, out));
            }
            _ => out.push(c),
        }
    }

    fn composite(&self, first: u32, second: u32) -> Option<u32> {
        if (L..L + LS).contains(&first) && (V..V + VS).contains(&second) {
            return Some(S + ((first - L) * VS + second - V) * TS);
        }
        let is_lv = (S..S + LS * VS * TS).contains(&first) && (first - S).is_multiple_of(TS);
        if is_lv && (T + 1..T + TS).contains(&second) {
            return Some(first + second - T);
        }
        self.composites.get(&(first, second)).copied()
    }

    /// NFD, NFC, NFKD or NFKC of a text.
    pub fn normalize(&self, text: &[u32], is_compatible: bool, is_composed: bool) -> Vec<u32> {
        let mut out = Vec::new();
        text.iter().for_each(|c| self.decompose(*c, is_compatible, &mut out));
        // The canonical ordering algorithm: a stable sort of what is between two starters (D109).
        for part in out.chunk_by_mut(|_, next| self.classes.contains_key(next)) {
            let marks = usize::from(self.class(part[0]) == 0);
            part[marks..].sort_by_key(|c| self.class(*c));
        }
        if is_composed { self.compose(&out) } else { out }
    }

    /// The canonical composition algorithm (D117).
    fn compose(&self, text: &[u32]) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let mut starter: Option<usize> = None;
        for c in text {
            let class = self.class(*c);
            // "C is blocked from A if and only if ccc(A) = 0 and there exists some character B between A and C in the coded character
            // sequence, i.e., <A, ... B, ... C>, and either ccc(B) = 0 or ccc(B) >= ccc(C)" (D115). The text is in canonical order.
            let is_blocked =
                starter.is_some_and(|s| s + 1 < out.len() && self.class(out[out.len() - 1]) >= class);
            let found = starter.filter(|_| !is_blocked).and_then(|s| Some((s, self.composite(out[s], *c)?)));
            if let Some((s, composite)) = found {
                out[s] = composite;
                continue;
            }
            if class == 0 {
                starter = Some(out.len());
            }
            out.push(*c);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The characters of UAX #15's figures and some with several marks: singletons, a composition exclusion, a non-starter
    /// decomposition, and a compatibility mapping.
    const FIGURES: &str = "ccc: 0 | 230 300..301 304 307 30A | 202 327 | 220 323 | 1 338 | 240 345\n\
        dt: None | Canonical 212B C5 C4 D4 2126 1E0B 1E0D 1E0A 1E69 1E63 1E61 344 958 1D6 DC FC | Compat FB01 | Super 2075\n CE= 958\n\
        dm> 212B C5 | C5 41 30A | 2126 3A9 | 1E0B 64 307 | 1E0D 64 323 | 1E61 73 307 | 1E63 73 323 | 1E69 1E63 307 | 344 308 301 |\
        958 915 93C | FB01 66 69 | 2075 35 | FC 75 308 | 1D6 FC 304";

    fn forms(text: &[u32]) -> [Vec<u32>; 4] {
        let data = Data::of(&FIGURES.replace("230 300..301 304 307 30A", "230 300..301 304 307..308 30A"));
        let own = Normalizer::new(&data).unwrap();
        [(false, false), (false, true), (true, false), (true, true)].map(|(k, c)| own.normalize(text, k, c))
    }

    /// spec 061 FR1, FR2: the examples of UAX #15's figures 3 to 6: NFD, NFC, NFKD and NFKC.
    #[test]
    fn forms_are_those_of_the_figures() {
        for (text, [nfd, nfc, nfkd, nfkc]) in [
            // Figure 3, singletons.
            (&[0x212B][..], [&[0x41, 0x30A][..], &[0xC5], &[0x41, 0x30A], &[0xC5]]),
            (&[0x2126], [&[0x3A9], &[0x3A9], &[0x3A9], &[0x3A9]]),
            // Figure 5, several combining marks.
            (
                &[0x1E0B, 0x323],
                [&[0x64, 0x323, 0x307], &[0x1E0D, 0x307], &[0x64, 0x323, 0x307], &[0x1E0D, 0x307]],
            ),
            // Figure 6, compatibility composites.
            (&[0xFB01], [&[0xFB01], &[0xFB01], &[0x66, 0x69], &[0x66, 0x69]]),
            (&[0x32, 0x2075], [&[0x32, 0x2075], &[0x32, 0x2075], &[0x32, 0x35], &[0x32, 0x35]]),
            // An excluded composite stays apart, and so does one that begins with a mark.
            (&[0x958], [&[0x915, 0x93C], &[0x915, 0x93C], &[0x915, 0x93C], &[0x915, 0x93C]]),
            (&[0x344], [&[0x308, 0x301], &[0x308, 0x301], &[0x308, 0x301], &[0x308, 0x301]]),
            // Composition goes on with what it has made.
            (&[0x75, 0x308, 0x304], [&[0x75, 0x308, 0x304], &[0x1D6], &[0x75, 0x308, 0x304], &[0x1D6]]),
            // A mark of the same class is in the way, and one of another class is not.
            (
                &[0x75, 0x301, 0x308],
                [&[0x75, 0x301, 0x308], &[0x75, 0x301, 0x308], &[0x75, 0x301, 0x308], &[0x75, 0x301, 0x308]],
            ),
            (
                &[0x75, 0x323, 0x308],
                [&[0x75, 0x323, 0x308], &[0xFC, 0x323], &[0x75, 0x323, 0x308], &[0xFC, 0x323]],
            ),
        ] {
            assert_eq!(forms(text), [nfd, nfc, nfkd, nfkc].map(<[u32]>::to_vec), "{text:04X?}");
        }
    }

    /// spec 061 FR2: Hangul by its arithmetic: the example of chapter 3, U+D4DB, and what composes with a syllable.
    #[test]
    fn hangul_is_arithmetic() {
        assert_eq!(forms(&[0xD4DB])[0], [0x1111, 0x1171, 0x11B6]);
        for (text, composed) in [
            (&[0x1111, 0x1171, 0x11B6][..], &[0xD4DB][..]),
            (&[0xD4CC, 0x11B6], &[0xD4DB]),
            (&[0xD4DB, 0x11B6], &[0xD4DB, 0x11B6]),
            (&[0xD4CC, 0x11A7], &[0xD4CC, 0x11A7]),
            (&[0x1112, 0x1175], &[0xD788]),
            (&[0x1113, 0x1175], &[0x1113, 0x1175]),
            (&[0x1100, 0x1176], &[0x1100, 0x1176]),
        ] {
            assert_eq!(forms(text)[1], composed, "{text:04X?}");
        }
    }
}
