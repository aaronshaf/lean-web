//! JPEG 2000 for its comparison (spec 070 FR7, FR21): codestreams of everything that `Pdf.Jpeg2000.Encode` can write (`Pdf.Run.Codestreams`), and OpenJPEG,
//! which both browsers have. On the reversible path every sample has to be the same, and on the other one, whose arithmetic is each decoder's, a sample can be
//! off by a little.
//!
//! pdf.js gets eight bits of each component for every point of the image. Of components with a sign nothing would be left below 0, so the other side gets
//! the same stream with that bit of the header (T.800, A.5.1) taken away: its samples are then those here and half of their range more.

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::compare::Comparison;
use crate::jpx::{self, Component, Stream, bytes, whole_of};

/// How many steps of a component the samples of two decoders may be apart on the irreversible path, and of 256 where it has more bits than pdf.js gets.
const NEAR: i64 = 1;

/// Where the header has the image's size, and behind it what each component is (T.800, table A.9).
const SIZE: usize = 8;
const COMPONENTS: usize = 42;

/// A codestream, and what the filter gives of it.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Case {
    kinds: Vec<String>,
    /// Why OpenJPEG doesn't take it, though T.800 allows it (`docs/disagreements.md`).
    refused: Vec<String>,
    data: String,
    components: Vec<Component>,
    faults: Vec<String>,
    wrong: String,
}

/// Eight bits of each component, those of a point next to each other, or why there are none.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Given {
    samples: String,
    wrong: String,
}

pub struct OpenJpeg;

/// Where the samples of a component are in the image.
struct Grid {
    /// The right and the lower end of the image, and its left and upper one.
    ends: [usize; 2],
    starts: [usize; 2],
    distances: Vec<[usize; 2]>,
}

fn grid(data: &[u8], components: usize) -> Result<Grid> {
    let number = |at: usize| -> Result<usize> {
        let own = data.get(at..at + 4).context("no header")?;
        Ok(own.iter().fold(0, |all, byte| all << 8 | usize::from(*byte)))
    };
    let distance = |i: usize| -> Result<[usize; 2]> {
        let own = data.get(COMPONENTS + 3 * i + 1..COMPONENTS + 3 * i + 3).context("no header")?;
        Ok([own[0].into(), own[1].into()])
    };
    Ok(Grid {
        ends: [number(SIZE)?, number(SIZE + 4)?],
        starts: [number(SIZE + 8)?, number(SIZE + 12)?],
        distances: (0..components).map(distance).collect::<Result<_>>()?,
    })
}

/// A sample as pdf.js gets it: with fewer bits what part it is of the greatest one, and with more the eight highest.
fn eight(value: i64, bits: usize) -> i64 {
    if bits > 8 { value >> (bits - 8) } else { value * 255 / ((1 << bits) - 1) }
}

impl Comparison for OpenJpeg {
    type Case = Case;
    type Theirs = Given;
    const MODULE: &'static str = "chrome/pdfjs/content/web/wasm/openjpeg.wasm";
    const SCRIPT: &'static str = include_str!("openjpeg.js");

    fn data<'a>(&self, case: &'a Case) -> &'a str {
        &case.data
    }

    fn question(&self, case: &Case) -> Option<Value> {
        let mut data = bytes(&case.data).ok()?;
        for i in 0..case.components.len() {
            *data.get_mut(COMPONENTS + 3 * i)? &= 0x7F;
        }
        let digits: String = data.iter().map(|byte| format!("{byte:02x}")).collect();
        case.refused.is_empty().then(|| json!({ "components": case.components.len(), "data": digits }))
    }

    fn difference(&self, case: &Case, theirs: &Given) -> Result<Option<String>> {
        if !case.wrong.is_empty() || !theirs.wrong.is_empty() {
            let is_none = !case.wrong.is_empty() && !theirs.wrong.is_empty();
            return Ok((!is_none).then(|| format!("here `{}`, there `{}`", case.wrong, theirs.wrong)));
        }
        if !case.faults.is_empty() {
            return Ok(Some(format!("said to break {}", case.faults.join(", "))));
        }
        let theirs = bytes(&theirs.samples)?;
        let count = case.components.len();
        let Grid { ends, starts, distances } = grid(&bytes(&case.data)?, count)?;
        let [wide, high] = [ends[0] - starts[0], ends[1] - starts[1]];
        ensure!(
            theirs.len() == wide * high * count,
            "{} samples for {wide} by {high} by {count}",
            theirs.len()
        );
        let steps = if case.kinds.iter().any(|kind| kind == "9-7") { NEAR } else { 0 };
        for (i, (own, distance)) in case.components.iter().zip(&distances).enumerate() {
            let ours = whole_of(own)?;
            let half = if own.signed { 1 << (own.bits - 1) } else { 0 };
            let near = steps << own.bits.saturating_sub(8);
            let first = [0, 1].map(|axis| starts[axis].div_ceil(distance[axis]));
            let at = |k: usize| -> usize {
                let [x, y] =
                    [(first[0] + k % own.width) * distance[0], (first[1] + k / own.width) * distance[1]];
                ((y - starts[1]) * wide + x - starts[0]) * count + i
            };
            // How many samples are further away than they may be, and by how much the farthest one is, of 255.
            let most = (1 << own.bits) - 1;
            let far = |(k, value): (usize, &i64)| -> Option<i64> {
                let (value, given) = (value + half, i64::from(theirs[at(k)]));
                let [least, greatest] =
                    [value - near, value + near].map(|value: i64| eight(value.clamp(0, most), own.bits));
                (!(least..=greatest).contains(&given)).then(|| (eight(value, own.bits) - given).abs())
            };
            let all: Vec<i64> = ours.iter().enumerate().filter_map(far).collect();
            if let Some(most) = all.iter().max() {
                let of = format!("{} of {} samples", all.len(), ours.len());
                return Ok(Some(format!("the component {i} differs in {of} by up to {most} of 255")));
            }
        }
        Ok(None)
    }

    fn kinds(&self, case: &Case) -> Vec<String> {
        if case.refused.is_empty() { case.kinds.clone() } else { case.refused.clone() }
    }

    fn known(&self) -> Result<Vec<(String, Case)>> {
        let mut all = Vec::new();
        for (name, Stream { components, data, gives }) in jpx::given(Path::new(jpx::PROFILES))? {
            let Some(samples) = gives.get(jpx::OPENJPEG) else { continue };
            all.push((format!("{}/{name}", jpx::PROFILES), known(components, data, samples)?));
        }
        Ok(all)
    }
}

/// The case as if we gave what OpenJPEG is known to give: its samples, eight bits of each, or nothing.
fn known(count: usize, data: String, samples: &Option<Vec<Vec<i64>>>) -> Result<Case> {
    let mut own = Case { data, components: vec![Component::default(); count], ..Case::default() };
    let Some(samples) = samples else {
        own.wrong = jpx::REFUSED.into();
        return Ok(own);
    };
    let Grid { ends, starts, distances } = grid(&bytes(&own.data)?, count)?;
    for (one, (values, distance)) in own.components.iter_mut().zip(samples.iter().zip(&distances)) {
        let size = |axis: usize| ends[axis].div_ceil(distance[axis]) - starts[axis].div_ceil(distance[axis]);
        let digits = values.iter().map(|value| format!("{value:04x}")).collect();
        *one = Component { bits: 8, signed: false, width: size(0), height: size(1), samples: digits };
    }
    Ok(own)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A header of an image from 1 to 4 and 2 to 4 with a component of each point and one of each second one.
    fn header() -> String {
        let numbers = [4u32, 4, 1, 2, 3, 2, 1, 2];
        let mut data = vec![0xFF, 0x4F, 0xFF, 0x51, 0, 0, 0, 0];
        data.extend(numbers.iter().flat_map(|own| own.to_be_bytes()));
        data.extend([0, 2, 7, 1, 1, 0x84, 2, 2]);
        data.iter().map(|byte| format!("{byte:02x}")).collect()
    }

    fn case(first: &str, second: &str) -> Case {
        let of = |bits, signed, width, height, samples: &str| json!({ "bits": bits, "signed": signed, "width": width, "height": height, "samples": samples });
        let components = json!([of(8, false, 3, 2, first), of(5, true, 1, 1, second)]);
        Case { data: header(), components: serde_json::from_value(components).unwrap(), ..Case::default() }
    }

    /// spec 070 FR21: each sample is held to the point of the image where it stands, one with a sign from the least value on.
    #[test]
    fn samples_are_compared_where_they_stand() {
        let own = case("000100020003000400050006", "fff1");
        // The second component has only the point 2, 2, and 5 bits: -15 is one step above the least.
        let given = |samples: &str| Given { samples: samples.into(), wrong: String::new() };
        assert_eq!(OpenJpeg.difference(&own, &given("010002080308040005000600")).unwrap(), None);
        let other = OpenJpeg.difference(&own, &given("010002090308040005000600")).unwrap();
        assert_eq!(other.as_deref(), Some("the component 1 differs in 1 of 1 samples by up to 1 of 255"));
        assert!(OpenJpeg.difference(&own, &given("0100")).is_err());
    }

    /// spec 070 FR21: on the irreversible path a sample can be a little off, and a stream that one side refuses is different.
    #[test]
    fn arithmetic_is_each_decoders_own() {
        let near = Given { samples: "020002100308040005000600".into(), wrong: String::new() };
        let mut own = case("000100020003000400050006", "fff1");
        assert!(OpenJpeg.difference(&own, &near).unwrap().is_some());
        own.kinds = vec!["9-7".into()];
        assert_eq!(OpenJpeg.difference(&own, &near).unwrap(), None);
        let none = Given { samples: String::new(), wrong: "abort".into() };
        assert!(OpenJpeg.difference(&own, &none).unwrap().is_some());
        own.wrong = "A.5".into();
        assert_eq!(OpenJpeg.difference(&own, &none).unwrap(), None);
    }

    /// spec 070 FR21: the other side is asked for the stream without signs, and not for one that it is known to refuse.
    #[test]
    fn signs_are_taken_away() {
        let mut own = case("", "");
        let asked = OpenJpeg.question(&own).unwrap();
        assert!(asked["data"].as_str().unwrap().ends_with("070101040202"));
        own.refused = vec!["a component without samples".into()];
        assert!(OpenJpeg.question(&own).is_none());
        assert_eq!([eight(16, 5), eight(31, 5), eight(4095, 12), eight(200, 8)], [131, 255, 255, 200]);
    }

    /// spec 004 FR20: what OpenJPEG is known to do otherwise is asked for as if we did it: its samples, or that it has none.
    #[test]
    fn known_differences_are_asked_for() {
        let own = known(2, header(), &Some(vec![vec![1, 2, 3, 4, 5, 6], vec![8]])).unwrap();
        let given = |samples: &str| Given { samples: samples.into(), wrong: String::new() };
        assert_eq!(OpenJpeg.difference(&own, &given("010002080308040005000600")).unwrap(), None);
        assert!(OpenJpeg.difference(&own, &given("010002080308040005000700")).unwrap().is_some());
        let own = known(2, header(), &None).unwrap();
        assert_eq!(
            OpenJpeg.difference(&own, &Given { samples: String::new(), wrong: "abort".into() }).unwrap(),
            None
        );
        assert!(OpenJpeg.difference(&own, &given("010002080308040005000600")).unwrap().is_some());
    }
}
