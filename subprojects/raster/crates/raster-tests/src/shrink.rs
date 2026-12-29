//! Making a scene that shows a difference smaller, as long as it still does.

use std::time::{Duration, Instant};

use anyhow::Result;

use crate::scene::{Call, Image, Scene, Stroke};
use crate::sides::{Different, Sides};

/// How often at most, with how many scenes at once, and how long.
const ROUNDS: usize = 40;
const TRIES: usize = 2_000;
const LONGEST: Duration = Duration::from_secs(120);

/// The scenes that are a little smaller than this one, the smallest first.
fn smaller(scene: &Scene) -> Vec<Scene> {
    let with = |path: Vec<Call>| Scene { path, ..scene.clone() };
    let mut scenes = Vec::new();
    let count = scene.path.len();
    let mut size = count / 2;
    while size > 0 {
        for start in (0..count).step_by(size) {
            let mut path = scene.path.clone();
            path.drain(start..(start + size).min(count));
            // The path of an image is wrong without a first `moveTo`.
            if !path.is_empty() && (scene.image.is_none() || path[0].name == "M") {
                scenes.push(with(path));
            }
        }
        size /= 2;
    }
    // All lengths of an image are integers, in 1024ths.
    let grids: &[f64] =
        if scene.image.is_some() { &[1.0 / 1024.0, 1.0 / 64.0] } else { &[1.0, 4.0, 64.0, 1024.0] };
    let rounder =
        |x: f64| grids.iter().map(|grid| (x * grid).round() / grid).find(|y| y.to_bits() != x.to_bits());
    for (i, call) in scene.path.iter().enumerate() {
        if matches!(call.name, "Q" | "C") {
            let mut path = scene.path.clone();
            path[i].name = "L";
            path[i].numbers = call.numbers[call.numbers.len() - 2..].to_vec();
            scenes.push(with(path));
        }
        for j in 0..call.numbers.len() {
            if let Some(rounded) = Some(call.numbers[j]).filter(|x| x.is_finite()).and_then(rounder) {
                let mut path = scene.path.clone();
                path[i].numbers[j] = rounded;
                scenes.push(with(path));
            }
        }
    }
    for (width, height) in [(scene.width / 2, scene.height), (scene.width, scene.height / 2)] {
        if width > 0 && height > 0 {
            scenes.push(Scene { width, height, ..scene.clone() });
        }
    }
    if let Some(image) = &scene.image {
        let mut simpler = Vec::new();
        if image.matrix.is_some() {
            simpler.push(Image { matrix: None, ..image.clone() });
        }
        if image.even_odd {
            simpler.push(Image { even_odd: false, ..image.clone() });
        }
        if let Some(stroke) = &image.stroke {
            let mut pens = Vec::new();
            if !stroke.dashes.is_empty() {
                pens.push(Stroke { dashes: Vec::new(), offset: 0.0, ..stroke.clone() });
            }
            pens.extend(rounder(stroke.offset).map(|offset| Stroke { offset, ..stroke.clone() }));
            pens.extend(
                rounder(stroke.width).filter(|x| *x > 0.0).map(|width| Stroke { width, ..stroke.clone() }),
            );
            simpler.extend(pens.into_iter().map(|pen| Image { stroke: Some(pen), ..image.clone() }));
        }
        scenes.extend(simpler.into_iter().map(|image| Scene { image: Some(image), ..scene.clone() }));
    }
    scenes
}

/// The smallest scene that is found from this one on and still is drawn differently.
pub fn shrink(sides: &Sides, mut different: Different) -> Result<Different> {
    let end = Instant::now() + LONGEST;
    for _ in 0..ROUNDS {
        if Instant::now() >= end {
            break;
        }
        let scenes = smaller(&different.scene).into_iter().take(TRIES).collect();
        match sides.compare("shrink", scenes)?.different.into_iter().next() {
            Some(smaller) => different = smaller,
            None => break,
        }
    }
    Ok(different)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 065 FR7: making a scene smaller comes to an end, and an image's path begins with a `moveTo` all the time.
    #[test]
    fn scenes_get_smaller() {
        let text = r#"{"width":40,"height":30,"image":{"aliased":true,"rule":"evenodd","matrix":[1,0,0,2,0,0],"stroke":[2048,4,100,3000,2000],"cap":"butt","join":"miter"},"path":[["M",1300,2000],["C",1000,2000,3700,4000,5000,6000],["L",7000,8001],["Z"]]}"#;
        let mut scene = Scene::read(text).expect("a scene");
        let mut steps = 0;
        while let Some(next) = smaller(&scene).into_iter().next() {
            assert!(next.path[0].name == "M");
            scene = next;
            steps += 1;
            assert!(steps < 100, "{scene}");
        }
        assert_eq!((scene.width, scene.height, scene.path.len()), (1, 1, 1));
    }
}
