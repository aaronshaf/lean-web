//! The comparison with the pinned browsers (spec 062 FR5, FR13, FR16): what a page gets of streams and bodies that nobody wrote, and what the library gives by the
//! rules of that browser. Before that, each browser is held to what the cases of `tests/profiles/` say of it.

use anyhow::{Context as _, Result};
use browsers::Kind;
use serde_json::json;
use sha2::{Digest as _, Sha256};

use crate::case::{Decoded, Format, Hex, answer};
use crate::compare::{self, Compared, Difference, Options};
use crate::page::{Case, Page, Seen};
use crate::random::{Random, damage, text};
use crate::shared::Known;
use crate::{brotli, decoders, node, profiles, zstd};

/// The names of `DecompressionStream` for its formats, and which browsers have them.
const STREAMS: [(&str, Format, &[Kind]); 4] = [
    ("deflate", Format::Zlib, &[Kind::Chromium, Kind::Firefox, Kind::Webkit]),
    ("deflate-raw", Format::Deflate, &[Kind::Chromium, Kind::Firefox, Kind::Webkit]),
    ("gzip", Format::Gzip, &[Kind::Chromium, Kind::Firefox, Kind::Webkit]),
    ("brotli", Format::Brotli, &[Kind::Firefox]),
];

/// The names of codings, with a format whose streams are bodies in them.
const CODINGS: [(&str, Format); 13] = [
    ("gzip", Format::Gzip),
    ("gzip", Format::Gzip),
    ("x-gzip", Format::Gzip),
    ("GZip", Format::Gzip),
    ("deflate", Format::Zlib),
    // Without its wrapper.
    ("deflate", Format::Deflate),
    ("br", Format::Brotli),
    ("br", Format::Brotli),
    ("zstd", Format::ZstdFile),
    ("zstd", Format::ZstdFile),
    ("Zstd", Format::Zstd),
    // No browser has these.
    ("compress", Format::Zlib),
    ("identity", Format::Gzip),
];

/// The first bytes of the codings with a dictionary (RFC 9842 §4, §5).
const DCB: [u8; 4] = [0xff, 0x44, 0x43, 0x42];
const DCZ: [u8; 8] = [0x5e, 0x2a, 0x4d, 0x18, 0x20, 0, 0, 0];

/// How many bodies get the same dictionary: a browser takes some time to keep one.
const FOR_ONE_DICTIONARY: usize = 60;

/// Of a body in `br` that ends before its stream does, WebKit gives the output when it has no more bytes than these. Of more it was seen to give all, or only
/// these, or these and a part of the rest, and nobody here knows why (docs/disagreements.md).
const OF_ONE_READ: usize = 8_192;

/// The most output that is taken from a coding to undo the one before it.
const INNER: usize = 1 << 24;

/// What Zstandard's reference decoder lets through that is corrupted by the text, where that depends on its processor or on what its memory has (the README of
/// the sub-project).
const LET_THROUGH: [&str; 3] = ["literalsStream", "tableEnd", "windowOffset"];

struct Sides {
    /// The name of the rules of the browser's content codings.
    rules: String,
    decoders: decoders::Sides,
    page: Page,
    /// The dictionary that is written with, and for how many more bodies.
    own: Option<(Vec<u8>, usize)>,
}

pub fn run(options: &Options) -> Result<bool> {
    let kind = Kind::named(&options.name)?;
    let node = options.input("node")?;
    let program = node::program(node)?;
    let directory = options.input(&options.name)?;
    let page = || Page::new(kind, directory, node);
    if options.cases.is_empty() {
        let held = profiles::held(&options.name, &mut page()?)
            .with_context(|| format!("{} does not do what a case says of it", options.name))?;
        println!("{held} cases of tests/profiles say what it does, and it does so");
    }
    compare::run(options, || {
        let decoders = decoders::Sides::new(&options.runner(), &program);
        Ok(Sides { rules: options.name.clone(), decoders, page: page()?, own: None })
    })
}

impl Sides {
    /// What the page would see by the rules here, and how the decoding ended. `in_pieces` is for a body of which not all is there at the beginning.
    fn ours(&mut self, case: &Case, in_pieces: bool) -> Result<(Seen, String)> {
        let request = match &case.format {
            Some(name) => {
                let format = STREAMS.iter().find(|(known, ..)| known == name).map(|(_, format, _)| format);
                json!({ "format": format, "data": case.data, "rules": "reference" })
            }
            None => request(case, &self.rules, in_pieces),
        };
        let Decoded { ended, used, size, crc32, .. } = answer(self.decoders.ours.ask(&request)?)?;
        // "If the end of the compressed input has been reached and there is additional input, throw a TypeError."
        let is_whole = ended == "done" && (case.format.is_none() || used == case.data.0.len());
        let seen = match is_whole {
            true => Seen { ended: ended.clone(), size, crc32 },
            false => Seen { ended: "error".to_string(), size: 0, crc32: 0 },
        };
        Ok((seen, ended))
    }

    /// Whether WebKit has lost the end of a body in `br` that ends too early: what it gives of one is the beginning of what there is. Of several codings the one
    /// that was cut short may be another than the last, and then only that there is one is looked at.
    fn is_cut_short(&mut self, case: &Case, theirs: &Seen) -> Result<bool> {
        if self.page.kind != Kind::Webkit || theirs.ended != "done" {
            return Ok(false);
        }
        let mut data = case.data.clone();
        for coding in case.codings.iter().rev() {
            let brotli = json!({ "format": "brotli", "data": data, "rules": "reference" });
            let own: Decoded = answer(self.decoders.ours.ask(&brotli)?)?;
            if coding == "br" && own.ended == "needsInput" && own.size > OF_ONE_READ {
                if case.codings.len() > 1 {
                    return Ok(true);
                }
                let first =
                    json!({ "format": "brotli", "data": data, "rules": "reference", "output": theirs.size });
                let first: Decoded = answer(self.decoders.ours.ask(&first)?)?;
                return Ok(
                    theirs.size >= OF_ONE_READ && (first.size, first.crc32) == (theirs.size, theirs.crc32)
                );
            }
            let undone = json!({ "format": "body", "codings": [coding], "data": data, "rules": self.rules, "show": INNER });
            let undone: Decoded = answer(self.decoders.ours.ask(&undone)?)?;
            let Some(output) = undone.output else { return Ok(false) };
            data = output;
        }
        Ok(false)
    }

    /// A body in one of the codings with a dictionary, which is one that others before it had.
    fn with_dictionary(&mut self, random: &mut Random) -> Case {
        let (dictionary, left) = match self.own.take() {
            Some((own, left)) if left > 0 => (own, left - 1),
            _ => {
                let mut own = text(random);
                // A browser keeps no empty one.
                own.push(random.byte());
                (own, FOR_ONE_DICTIONARY)
            }
        };
        self.own = Some((dictionary.clone(), left));
        let is_brotli = random.percent(50);
        let stream = if is_brotli {
            brotli::stream(random, false, &Known::of(&dictionary))
        } else {
            let known = zstd::Dictionary::raw(&dictionary);
            (0..random.within(1, 3)).flat_map(|_| zstd::frame(random, &known).bytes).collect()
        };
        let mut hash = Sha256::digest(&dictionary).to_vec();
        if random.percent(5) {
            hash = damage(random, &hash);
        }
        let magic = if is_brotli { &DCB[..] } else { &DCZ[..] };
        let magic = if random.percent(4) { damage(random, magic) } else { magic.to_vec() };
        let stream = if random.percent(50) { damage(random, &stream) } else { stream };
        let data = Hex([magic, hash, stream].concat());
        let coding = if is_brotli { "dcb" } else { "dcz" };
        Case { format: None, codings: vec![coding.to_string()], dictionary: Some(Hex(dictionary)), data }
    }
}

/// What the library is asked about a body, by the rules of a browser or of the text.
pub fn request(case: &Case, rules: &str, in_pieces: bool) -> serde_json::Value {
    let mut request = json!({ "format": "body", "codings": case.codings, "data": case.data, "rules": rules });
    if in_pieces {
        request["inPieces"] = json!(true);
    }
    if let Some(Hex(own)) = &case.dictionary {
        request["hash"] = json!(Hex(Sha256::digest(own).to_vec()));
        request["dictionary"] = json!(case.dictionary);
    }
    request
}

impl compare::Sides for Sides {
    type Case = Case;

    /// A browser is several programs.
    const PROCESSORS: usize = 4;

    fn fresh(&mut self, random: &mut Random) -> Result<(Case, Compared)> {
        let kind = self.page.kind;
        let case = if random.percent(30) {
            let known: Vec<_> = STREAMS.iter().filter(|(.., kinds)| kinds.contains(&kind)).collect();
            let (name, format, _) = **random.pick(&known);
            let (case, _) = self.decoders.write(random, format, false)?;
            Case { format: Some(name.to_string()), codings: Vec::new(), dictionary: None, data: case.data }
        } else if kind != Kind::Webkit && random.percent(30) {
            self.with_dictionary(random)
        } else {
            let (name, format) = *random.pick(&CODINGS);
            let (case, _) = self.decoders.write(random, format, false)?;
            let (mut codings, mut body) = (vec![name.to_string()], case.data.0);
            // Few responses have several, and most of those are encoded again as they are.
            while random.percent(15) && codings.len() < 4 {
                let (name, format) = *random.pick(&CODINGS);
                body = self.decoders.encode(random, format, None, body)?;
                codings.push(name.to_string());
                if random.percent(20) {
                    body = damage(random, &body);
                }
            }
            Case { format: None, codings, dictionary: None, data: Hex(body) }
        };
        let compared = self.compare(&case)?;
        Ok((case, compared))
    }

    fn compare(&mut self, case: &Case) -> Result<Compared> {
        let ((ours, ended), theirs) = (self.ours(case, false)?, self.page.ask(case)?);
        if ours == theirs {
            return Ok(Compared::Alike(ours.ended));
        }
        if case.format.is_none() && self.ours(case, true)?.0 == theirs {
            return Ok(Compared::Alike(format!("{}, since it came in pieces", theirs.ended)));
        }
        if LET_THROUGH.iter().any(|name| ended.ends_with(name)) {
            return Ok(Compared::Known(ended));
        }
        if self.is_cut_short(case, &theirs)? {
            return Ok(Compared::Known("less of a body that ends too early".to_string()));
        }
        let what = if ours.ended == theirs.ended { "output" } else { "end" };
        let (ours, theirs) = (format!("{ours:?} for {ended}"), format!("{theirs:?}"));
        Ok(Compared::Different(Difference { what: what.to_string(), ours, theirs }))
    }

    fn kind(case: &Case) -> String {
        match (&case.format, &case.codings[..]) {
            (Some(format), _) => format!("a stream of {format}"),
            (_, [coding]) => format!("a body in {coding}"),
            (_, codings) => format!("a body in {} codings", codings.len()),
        }
    }

    fn bytes(case: &mut Case) -> &mut Vec<u8> {
        &mut case.data.0
    }
}
