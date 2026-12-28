//! A shape to fill, and the area to do it in.

use std::fmt;

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::{Value, json};

/// A call of a canvas.
#[derive(Clone, PartialEq)]
pub struct Call {
    pub name: &'static str,
    pub numbers: Vec<f64>,
}

/// The calls: `moveTo`, `lineTo`, `quadraticCurveTo`, `bezierCurveTo`, `closePath`, `arc`, `ellipse`, `arcTo`, `rect` and
/// `roundRect` with two numbers for each radius, `beginPath` and `fill`; and how many numbers each has. The last one of
/// `arc` and `ellipse` says whether it goes counterclockwise.
const CALLS: [(&str, &[usize]); 12] = [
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
];

/// Paths that are filled with black, on nothing.
#[derive(Clone, PartialEq)]
pub struct Scene {
    pub width: usize,
    pub height: usize,
    /// Every pixel is in or out. The calls are the first five then, and the numbers multiples of 1/1024 below 16384.
    pub aliased: bool,
    pub even_odd: bool,
    /// The numbers of `setTransform`, if the canvas has a matrix.
    pub matrix: Option<[f64; 6]>,
    /// The calls, after which the path that is there is filled once more. What a canvas does with a path can depend on what
    /// it has drawn before.
    pub path: Vec<Call>,
}

impl Call {
    pub fn new(name: &'static str, numbers: &[f64]) -> Self {
        Self { name, numbers: numbers.to_vec() }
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

fn written(number: f64) -> Value {
    if number.is_finite() {
        json!(number)
    } else if number.is_nan() {
        json!("NaN")
    } else {
        json!(if number > 0.0 { "Infinity" } else { "-Infinity" })
    }
}

impl Scene {
    pub fn read(text: &str) -> Result<Self> {
        let value: Value = serde_json::from_str(text)?;
        let side = |name: &str| -> Result<usize> {
            Ok(usize::try_from(value[name].as_u64().with_context(|| format!("no {name}"))?)?)
        };
        let numbers = |values: &[Value]| -> Result<Vec<f64>> {
            let numbers: Option<Vec<f64>> = values.iter().map(read_number).collect();
            numbers.context("something else than a number")
        };
        let mut path = Vec::new();
        for call in value["path"].as_array().context("no path")? {
            let call = call.as_array().context("a call is a list")?;
            let name = call.first().and_then(Value::as_str).context("a call has no name")?;
            let numbers = numbers(&call[1..])?;
            let known =
                CALLS.into_iter().find(|(known, counts)| *known == name && counts.contains(&numbers.len()));
            let Some((name, _)) = known else { bail!("no call {name} with {} numbers", numbers.len()) };
            path.push(Call { name, numbers });
        }
        let matrix = match value.get("matrix") {
            None => None,
            Some(matrix) => {
                let numbers = numbers(matrix.as_array().context("a matrix is a list")?)?;
                Some(numbers.try_into().ok().context("a matrix has six numbers")?)
            }
        };
        ensure!(["nonzero", "evenodd"].map(Some).contains(&value["rule"].as_str()), "no rule");
        let even_odd = value["rule"].as_str() == Some("evenodd");
        let aliased = value["aliased"].as_bool().unwrap_or(false);
        let (width, height) = (side("width")?, side("height")?);
        Ok(Self { width, height, aliased, even_odd, matrix, path })
    }

    fn json(&self, number: impl Fn(f64) -> Value) -> Value {
        let numbers = |numbers: &[f64]| -> Vec<Value> { numbers.iter().map(|x| number(*x)).collect() };
        let calls: Vec<Value> = self
            .path
            .iter()
            .map(|call| {
                Value::Array(std::iter::once(json!(call.name)).chain(numbers(&call.numbers)).collect())
            })
            .collect();
        let rule = if self.even_odd { "evenodd" } else { "nonzero" };
        let mut scene = json!({ "width": self.width, "height": self.height, "rule": rule, "path": calls });
        if self.aliased {
            scene["aliased"] = json!(true);
        }
        if let Some(matrix) = &self.matrix {
            scene["matrix"] = Value::Array(numbers(matrix));
        }
        scene
    }

    /// What the Lean program is asked: numbers are the bits of binary64 numbers.
    pub fn request(&self) -> String {
        self.json(|x| json!(x.to_bits())).to_string()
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
        for _ in 0..2_000 {
            let (_, scene) = shape(&mut random);
            let read = Scene::read(&scene.to_string()).expect("a scene");
            assert_eq!(read.request(), scene.request());
        }
        assert!(Scene::read(r#"{"width":1,"height":1,"rule":"nonzero","path":[["L",1]]}"#).is_err());
        assert!(Scene::read(r#"{"width":1,"height":1,"rule":"nonzero","path":[["L",1,"x"]]}"#).is_err());
    }

    /// spec 065 FR7: a seed gives the same shapes everywhere, another one others, of every kind.
    #[test]
    fn seeds_give_the_same_shapes() {
        let shapes = |seed: u64| -> Vec<(&str, String)> {
            let mut random = Random::new(seed);
            (0..2_000).map(|_| shape(&mut random)).map(|(kind, scene)| (kind, scene.request())).collect()
        };
        assert_eq!(shapes(1), shapes(1));
        assert_ne!(shapes(1), shapes(2));
        let kinds: std::collections::BTreeSet<&str> = shapes(3).into_iter().map(|(kind, _)| kind).collect();
        assert_eq!(kinds.len(), 9, "{kinds:?}");
    }
}
