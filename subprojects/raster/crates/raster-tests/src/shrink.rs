//! Making a scene that shows a difference smaller, as long as it still does.

use anyhow::Result;

use crate::scene::Scene;
use crate::sides::{Different, Sides};

/// How often at most, and with how many scenes at once.
const ROUNDS: usize = 40;
const TRIES: usize = 2_000;

/// The scenes that are a little smaller than this one, the smallest first.
fn smaller(scene: &Scene) -> Vec<Scene> {
    let mut scenes = Vec::new();
    let count = scene.path.len();
    let mut size = count / 2;
    while size > 0 {
        for start in (0..count).step_by(size) {
            let mut path = scene.path.clone();
            path.drain(start..(start + size).min(count));
            // The path of an image is wrong without a first `moveTo`.
            if !path.is_empty() && (!scene.aliased || path[0].name == "M") {
                scenes.push(Scene { path, ..scene.clone() });
            }
        }
        size /= 2;
    }
    for (i, call) in scene.path.iter().enumerate() {
        if matches!(call.name, "Q" | "C") {
            let mut path = scene.path.clone();
            path[i].name = "L";
            path[i].numbers = call.numbers[call.numbers.len() - 2..].to_vec();
            scenes.push(Scene { path, ..scene.clone() });
        }
        for j in 0..call.numbers.len() {
            for grid in [1.0, 4.0, 64.0, 1024.0] {
                let rounded = (call.numbers[j] * grid).round() / grid;
                if call.numbers[j].is_finite() && rounded.to_bits() != call.numbers[j].to_bits() {
                    let mut path = scene.path.clone();
                    path[i].numbers[j] = rounded;
                    scenes.push(Scene { path, ..scene.clone() });
                    break;
                }
            }
        }
    }
    for (width, height) in [(scene.width / 2, scene.height), (scene.width, scene.height / 2)] {
        if width > 0 && height > 0 {
            scenes.push(Scene { width, height, ..scene.clone() });
        }
    }
    if scene.aliased {
        scenes.push(Scene { aliased: false, ..scene.clone() });
    }
    if let Some(matrix) = scene.matrix {
        scenes.push(Scene { matrix: None, ..scene.clone() });
        for i in 0..6 {
            let mut rounded = matrix;
            rounded[i] = (matrix[i] * 4.0).round() / 4.0;
            if rounded[i].to_bits() != matrix[i].to_bits() {
                scenes.push(Scene { matrix: Some(rounded), ..scene.clone() });
            }
        }
    }
    if scene.even_odd {
        scenes.push(Scene { even_odd: false, ..scene.clone() });
    }
    scenes
}

/// The smallest scene that is found from this one on and still is drawn differently.
pub fn shrink(sides: &Sides, mut different: Different) -> Result<Different> {
    for _ in 0..ROUNDS {
        let scenes = smaller(&different.scene).into_iter().take(TRIES).collect();
        match sides.compare("shrink", scenes)?.into_iter().next() {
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
        let text = r#"{"width":40,"height":30,"rule":"evenodd","aliased":true,"path":[["M",1.3,2],["C",1,2,3.7,4,5,6],["L",7,8.001],["Z"]]}"#;
        let mut scene = Scene::read(text).expect("a scene");
        let mut steps = 0;
        while let Some(next) = smaller(&scene).into_iter().next() {
            assert!(!next.aliased || next.path[0].name == "M");
            scene = next;
            steps += 1;
            assert!(steps < 100, "{scene}");
        }
        assert_eq!((scene.width, scene.height, scene.path.len()), (1, 1, 1));
    }
}
