//! A shape to fill, and the area to do it in.

use std::fmt;

use anyhow::{Context as _, Result, bail};
use serde_json::{Value, json};

/// A step of a path, as the canvas has them: `moveTo`, `lineTo`, `quadraticCurveTo`, `bezierCurveTo` and `closePath`.
#[derive(Clone, PartialEq)]
pub struct Step {
    pub name: char,
    pub numbers: Vec<f32>,
}

/// The steps by their names, each with how many numbers it has.
const STEPS: [(char, usize); 5] = [('M', 2), ('L', 2), ('Q', 4), ('C', 6), ('Z', 0)];

/// A path that is filled with black, on nothing.
#[derive(Clone, PartialEq)]
pub struct Scene {
    pub width: usize,
    pub height: usize,
    /// Every pixel is in or out. The numbers are multiples of 1/1024 then, below 16384.
    pub aliased: bool,
    pub even_odd: bool,
    pub path: Vec<Step>,
}

impl Step {
    pub fn new(name: char, numbers: &[f64]) -> Self {
        let most = f64::from(f32::MAX);
        #[expect(clippy::cast_possible_truncation, reason = "that is what a canvas does with its numbers")]
        let numbers = numbers.iter().map(|x| x.clamp(-most, most) as f32).collect();
        Self { name, numbers }
    }
}

impl Scene {
    pub fn read(text: &str) -> Result<Self> {
        let value: Value = serde_json::from_str(text)?;
        let side = |name: &str| -> Result<usize> {
            Ok(usize::try_from(value[name].as_u64().with_context(|| format!("no {name}"))?)?)
        };
        let mut path = Vec::new();
        for step in value["path"].as_array().context("no path")? {
            let step = step.as_array().context("a step is a list")?;
            let name = step.first().and_then(Value::as_str).and_then(|name| name.chars().next());
            let name = name.context("a step has no name")?;
            let numbers: Option<Vec<f64>> = step[1..].iter().map(Value::as_f64).collect();
            let numbers = numbers.context("a step has something else than numbers")?;
            if !STEPS.contains(&(name, numbers.len())) {
                bail!("no step {name} with {} numbers", numbers.len());
            }
            path.push(Step::new(name, &numbers));
        }
        let even_odd = value["rule"].as_str() == Some("evenodd");
        let aliased = value["aliased"].as_bool().unwrap_or(false);
        Ok(Self { width: side("width")?, height: side("height")?, aliased, even_odd, path })
    }

    fn json(&self, number: impl Fn(f32) -> Value) -> Value {
        let steps: Vec<Value> = self
            .path
            .iter()
            .map(|step| {
                let numbers = step.numbers.iter().map(|x| number(*x));
                Value::Array(std::iter::once(json!(step.name.to_string())).chain(numbers).collect())
            })
            .collect();
        let rule = if self.even_odd { "evenodd" } else { "nonzero" };
        let mut scene = json!({ "width": self.width, "height": self.height, "rule": rule, "path": steps });
        if self.aliased {
            scene["aliased"] = json!(true);
        }
        scene
    }

    /// What the Lean program is asked: numbers are the bits of binary32 numbers.
    pub fn request(&self) -> String {
        self.json(|x| json!(x.to_bits())).to_string()
    }
}

/// The scene as a line of JSON, whose numbers are exact.
impl fmt::Display for Scene {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.json(|x| json!(f64::from(x))))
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
        for _ in 0..500 {
            let (_, scene) = shape(&mut random);
            let read = Scene::read(&scene.to_string()).expect("a scene");
            assert_eq!(read.request(), scene.request());
        }
        assert!(Scene::read(r#"{"width":1,"height":1,"rule":"nonzero","path":[["L",1]]}"#).is_err());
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
        assert_eq!(kinds.len(), 6, "{kinds:?}");
    }
}
