//! What is drawn, and the area to do it in.

use std::fmt;

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::{Value, json};

/// A call of a canvas.
#[derive(Clone, PartialEq)]
pub struct Call {
    pub name: &'static str,
    /// The one word that it is given, if it is given one.
    pub word: Option<&'static str>,
    pub numbers: Vec<f64>,
}

/// The calls that take numbers, and how many. `M`, `L`, `Q`, `C` and `Z` are `moveTo`, `lineTo`, `quadraticCurveTo`,
/// `bezierCurveTo` and `closePath`. The last number of `arc` and `ellipse` says whether it goes counterclockwise, and
/// `roundRect` has two for each radius. `lineWidth`, `miterLimit` and `lineDashOffset` are set, and `getImageData`
/// asks for one pixel, so that the canvas draws what it has recorded.
const CALLS: [(&str, &[usize]); 28] = [
    ("M", &[2]),
    ("L", &[2]),
    ("Q", &[4]),
    ("C", &[6]),
    ("Z", &[0]),
    ("arc", &[6]),
    ("ellipse", &[8]),
    ("arcTo", &[5]),
    ("rect", &[4]),
    ("roundRect", &[4, 6, 8, 10, 12, 14]),
    ("beginPath", &[0]),
    ("fill", &[0]),
    ("stroke", &[0]),
    ("fillRect", &[4]),
    ("strokeRect", &[4]),
    ("clearRect", &[4]),
    ("scale", &[2]),
    ("rotate", &[1]),
    ("translate", &[2]),
    ("transform", &[6]),
    ("setTransform", &[6]),
    ("resetTransform", &[0]),
    ("save", &[0]),
    ("restore", &[0]),
    ("lineWidth", &[1]),
    ("miterLimit", &[1]),
    ("lineDashOffset", &[1]),
    ("getImageData", &[0]),
];

/// The ones that take a word, and which.
const WORDS: [(&str, &[&str]); 3] =
    [("fill", &["nonzero", "evenodd"]), ("lineCap", &CAPS), ("lineJoin", &JOINS)];

pub const CAPS: [&str; 3] = ["butt", "round", "square"];
pub const JOINS: [&str; 3] = ["miter", "round", "bevel"];

/// How an SVG image draws its path or its rectangle, which is the only call that it has then. All of its lengths are
/// integers, in 1024ths of a pixel.
#[derive(Clone, PartialEq)]
pub struct Image {
    /// Whether every pixel is in or out.
    pub aliased: bool,
    pub even_odd: bool,
    /// The numbers of `matrix()`, integers as well.
    pub matrix: Option<[f64; 6]>,
    /// The path is filled without it.
    pub stroke: Option<Stroke>,
}

#[derive(Clone, PartialEq)]
pub struct Stroke {
    pub width: f64,
    pub miter_limit: f64,
    pub cap: &'static str,
    pub join: &'static str,
    pub offset: f64,
    pub dashes: Vec<f64>,
}

/// Calls that draw in black, on nothing.
#[derive(Clone, PartialEq)]
pub struct Scene {
    pub width: usize,
    pub height: usize,
    pub image: Option<Image>,
    pub path: Vec<Call>,
}

impl Call {
    pub fn new(name: &'static str, numbers: &[f64]) -> Self {
        Self { name, word: None, numbers: numbers.to_vec() }
    }

    pub fn word(name: &'static str, word: &'static str) -> Self {
        Self { name, word: Some(word), numbers: Vec::new() }
    }

    fn read(value: &Value) -> Result<Self> {
        let call = value.as_array().context("a call is a list")?;
        let name = call.first().and_then(Value::as_str).context("a call has no name")?;
        let known = |word: &str| -> Option<(&'static str, &'static str)> {
            let (name, words) = WORDS.into_iter().find(|(known, _)| *known == name)?;
            Some((name, words.iter().find(|known| **known == word)?))
        };
        if let Some((name, word)) = call.get(1).and_then(Value::as_str).and_then(known) {
            return Ok(Self::word(name, word));
        }
        let numbers = read_numbers(&call[1..])?;
        if name == "setLineDash" {
            return Ok(Self::new("setLineDash", &numbers));
        }
        let known =
            CALLS.into_iter().find(|(known, counts)| *known == name && counts.contains(&numbers.len()));
        let Some((name, _)) = known else { bail!("no call {name} with {} numbers", numbers.len()) };
        Ok(Self::new(name, &numbers))
    }

    fn json(&self, number: impl Fn(f64) -> Value) -> Value {
        let arguments = self.word.map(|word| json!(word)).into_iter();
        let name = std::iter::once(json!(self.name));
        Value::Array(name.chain(arguments).chain(self.numbers.iter().map(|x| number(*x))).collect())
    }
}

/// A number, or what JSON has none for.
fn read_number(value: &Value) -> Option<f64> {
    value.as_f64().or_else(|| match value.as_str()? {
        "Infinity" => Some(f64::INFINITY),
        "-Infinity" => Some(f64::NEG_INFINITY),
        "NaN" => Some(f64::NAN),
        _ => None,
    })
}

fn read_numbers(values: &[Value]) -> Result<Vec<f64>> {
    let numbers: Option<Vec<f64>> = values.iter().map(read_number).collect();
    numbers.context("something else than a number")
}

fn written(number: f64) -> Value {
    if number.is_finite() {
        json!(number)
    } else if number.is_nan() {
        json!("NaN")
    } else {
        json!(if number > 0.0 { "Infinity" } else { "-Infinity" })
    }
}

/// One of some words.
fn one_of(value: &Value, words: &[&'static str]) -> Result<&'static str> {
    let word = value.as_str().context("no word")?;
    words.iter().find(|known| **known == word).copied().with_context(|| format!("no `{word}`"))
}

impl Image {
    fn read(value: &Value) -> Result<Self> {
        let list = |name: &str| match value.get(name) {
            None => Ok(None),
            Some(list) => read_numbers(list.as_array().context("no list")?).map(Some),
        };
        let matrix = match list("matrix")? {
            None => None,
            Some(numbers) => Some(numbers.try_into().ok().context("a matrix has six numbers")?),
        };
        let stroke = match list("stroke")?.as_deref() {
            None => None,
            Some([width, miter_limit, offset, dashes @ ..]) => Some(Stroke {
                width: *width,
                miter_limit: *miter_limit,
                cap: one_of(&value["cap"], &CAPS)?,
                join: one_of(&value["join"], &JOINS)?,
                offset: *offset,
                dashes: dashes.to_vec(),
            }),
            Some(_) => bail!("a stroke has a width, a miter limit and an offset"),
        };
        Ok(Self {
            aliased: value["aliased"].as_bool().unwrap_or(false),
            even_odd: one_of(&value["rule"], &["nonzero", "evenodd"])? == "evenodd",
            matrix,
            stroke,
        })
    }

    fn json(&self, number: impl Fn(f64) -> Value) -> Value {
        let numbers =
            |numbers: &[f64]| -> Value { Value::Array(numbers.iter().map(|x| number(*x)).collect()) };
        let rule = if self.even_odd { "evenodd" } else { "nonzero" };
        let mut image = json!({ "aliased": self.aliased, "rule": rule });
        if let Some(matrix) = &self.matrix {
            image["matrix"] = numbers(matrix);
        }
        if let Some(stroke) = &self.stroke {
            let pen = [stroke.width, stroke.miter_limit, stroke.offset];
            image["stroke"] = numbers(&[&pen, stroke.dashes.as_slice()].concat());
            image["cap"] = json!(stroke.cap);
            image["join"] = json!(stroke.join);
        }
        image
    }
}

impl Scene {
    pub fn read(text: &str) -> Result<Self> {
        let value: Value = serde_json::from_str(text)?;
        let side = |name: &str| -> Result<usize> {
            Ok(usize::try_from(value[name].as_u64().with_context(|| format!("no {name}"))?)?)
        };
        let path: Vec<Call> =
            value["path"].as_array().context("no path")?.iter().map(Call::read).collect::<Result<_>>()?;
        let image = value.get("image").map(Image::read).transpose()?;
        ensure!(image.is_none() || !path.is_empty(), "an image without a path");
        Ok(Self { width: side("width")?, height: side("height")?, image, path })
    }

    fn json(&self, number: impl Fn(f64) -> Value) -> Value {
        let calls: Vec<Value> = self.path.iter().map(|call| call.json(&number)).collect();
        let mut scene = json!({ "width": self.width, "height": self.height, "path": calls });
        if let Some(image) = &self.image {
            scene["image"] = image.json(number);
        }
        scene
    }

    /// What the Lean program is asked: numbers are the bits of binary64 numbers. It has to know which arccosine the C
    /// library of this machine has.
    pub fn request(&self, acos: &str) -> String {
        let mut request = self.json(|x| json!(x.to_bits()));
        request["acos"] = json!(acos);
        request.to_string()
    }
}

/// The scene as a line of JSON, whose numbers are exact.
impl fmt::Display for Scene {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.json(written))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::Random;
    use crate::shapes::shape;

    /// spec 065 FR7: a scene that is kept as a line of JSON is the same one when it is read again, to the last bit.
    #[test]
    fn scenes_are_read_as_they_are_written() {
        let mut random = Random::new(7);
        for _ in 0..4_000 {
            let (_, scene) = shape(&mut random);
            let read = Scene::read(&scene.to_string()).expect("a scene");
            assert_eq!(read.request("fused"), scene.request("fused"));
        }
        assert!(Scene::read(r#"{"width":1,"height":1,"path":[["L",1]]}"#).is_err());
        assert!(Scene::read(r#"{"width":1,"height":1,"path":[["L",1,"x"]]}"#).is_err());
        assert!(Scene::read(r#"{"width":1,"height":1,"path":[["lineCap","miter"]]}"#).is_err());
    }

    /// spec 065 FR7: a seed gives the same shapes everywhere, another one others, of every kind.
    #[test]
    fn seeds_give_the_same_shapes() {
        let shapes = |seed: u64| -> Vec<(&str, String)> {
            let mut random = Random::new(seed);
            (0..4_000)
                .map(|_| shape(&mut random))
                .map(|(kind, scene)| (kind, scene.request("fused")))
                .collect()
        };
        assert_eq!(shapes(1), shapes(1));
        assert_ne!(shapes(1), shapes(2));
        let kinds: std::collections::BTreeSet<&str> = shapes(3).into_iter().map(|(kind, _)| kind).collect();
        assert_eq!(kinds.len(), crate::shapes::KINDS, "{kinds:?}");
    }
}
