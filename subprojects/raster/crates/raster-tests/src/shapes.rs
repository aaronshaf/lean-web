//! Shapes by chance: few and many corners, straight and curved sides, inside of the area and beyond it, on the grid of
//! pixels and off it.

use crate::random::Random;
use crate::scene::{Scene, Step};

/// Where the numbers of a shape are: the area with something around it, and the grid that they are on.
struct Place {
    left: f64,
    right: f64,
    top: f64,
    bottom: f64,
    /// How many places there are in a pixel, or none for any place.
    grid: Option<f64>,
}

impl Place {
    fn new(random: &mut Random, width: f64, height: f64) -> Self {
        let grid = match random.below(8) {
            0 => Some(1.0),
            1 => Some(2.0),
            2 => Some(4.0),
            3 => Some(16.0),
            _ => None,
        };
        // Most shapes are inside, or leave the area at one side or more.
        let around = |random: &mut Random| match random.below(6) {
            0 => random.between(0.0, 20.0),
            1 => random.between(0.0, 2000.0),
            2 => -random.between(0.0, 0.5),
            _ => 0.0,
        };
        let (left, right) = (-around(random) * 1.0, width + around(random));
        let (top, bottom) = (-around(random) * 1.0, height + around(random));
        // Skia gives up on numbers that are close to the largest ones.
        if random.one_in(200) {
            let far = 10_f64.powf(random.between(3.0, 38.4));
            return Self { left: -far, right: far, top: -far, bottom: far, grid: None };
        }
        // Some are small.
        if random.one_in(4) {
            let (x, y) = (random.between(0.0, width), random.between(0.0, height));
            let size = random.between(0.1, 6.0);
            return Self { left: x - size, right: x + size, top: y - size, bottom: y + size, grid };
        }
        Self { left, right, top, bottom, grid }
    }

    fn snap(&self, x: f64) -> f64 {
        self.grid.map_or(x, |grid| (x * grid).round() / grid)
    }

    fn point(&self, random: &mut Random) -> [f64; 2] {
        [self.snap(random.between(self.left, self.right)), self.snap(random.between(self.top, self.bottom))]
    }
}

/// A shape, and what kind it is.
pub fn shape(random: &mut Random) -> (&'static str, Scene) {
    let side = |random: &mut Random| match random.below(4) {
        0 => 1 + random.below(12),
        1 => 40 + random.below(60),
        _ => 12 + random.below(40),
    };
    let (mut width, mut height) = (side(random), side(random));
    // Skia does not antialias what is beyond 8191 pixels.
    let wide = random.one_in(200);
    if wide {
        (width, height) = (8180 + random.below(200), 1 + random.below(8));
        if random.one_in(3) {
            (width, height) = (height, width);
        }
    }
    #[expect(clippy::cast_precision_loss, reason = "sides are small")]
    let place = Place::new(random, width as f64, height as f64);
    let (kind, path) = match random.below(10) {
        0 => ("rectangles, or almost", rectangle(random, &place)),
        1 | 2 => ("round, or with corners on an ellipse", round(random, &place)),
        3 => ("many short sides", many(random, &place)),
        _ => ("any steps", any(random, &place)),
    };
    let is_near = path.iter().flat_map(|step| &step.numbers).all(|number| number.abs() < 16384.0);
    let aliased = random.one_in(4) && is_near;
    let mut scene = Scene { width, height, aliased, even_odd: random.one_in(3), path };
    if scene.aliased {
        for number in scene.path.iter_mut().flat_map(|step| &mut step.numbers) {
            *number = (*number * 1024.0).round() / 1024.0;
        }
    }
    let kind = if wide {
        "beyond 8191 pixels"
    } else if scene.aliased {
        "without antialiasing"
    } else {
        kind
    };
    (kind, scene)
}

/// A rectangle, or something near one.
fn rectangle(random: &mut Random, place: &Place) -> Vec<Step> {
    let ([a, b], [c, d]) = (place.point(random), place.point(random));
    let mut corners = vec![[a, b], [c, b], [c, d], [a, d]];
    if random.one_in(2) {
        corners.reverse();
    }
    let turns = random.below(4);
    corners.rotate_left(turns);
    if random.one_in(4) {
        // a point on a side, or somewhere else
        let i = 1 + random.below(3);
        let [[x, y], [z, w]] = [corners[i - 1], corners[i]];
        let middle = if random.one_in(3) { place.point(random) } else { [(x + z) / 2.0, (y + w) / 2.0] };
        corners.insert(i, middle);
    }
    let mut path = polygon(&corners);
    if random.one_in(3) {
        path.push(Step::new('L', &corners[0]));
    }
    if random.one_in(2) {
        path.push(Step::new('Z', &[]));
    }
    path
}

fn polygon(corners: &[[f64; 2]]) -> Vec<Step> {
    corners.iter().enumerate().map(|(i, p)| Step::new(if i == 0 { 'M' } else { 'L' }, p)).collect()
}

/// A shape that turns one way only: a polygon in an ellipse, with straight sides or curves around it.
fn round(random: &mut Random, place: &Place) -> Vec<Step> {
    let ([a, b], [c, d]) = (place.point(random), place.point(random));
    let (x, y, w, h) = ((a + c) / 2.0, (b + d) / 2.0, (c - a) / 2.0, (d - b) / 2.0);
    let most = if random.one_in(5) { 60 } else { 8 };
    let count = 3 + random.below(most);
    let mut angles: Vec<f64> = (0..count).map(|_| random.between(0.0, std::f64::consts::TAU)).collect();
    angles.sort_by(f64::total_cmp);
    if random.one_in(2) {
        angles.reverse();
    }
    let on = |angle: f64, size: f64| [x + w * size * angle.cos(), y + h * size * angle.sin()];
    // straight sides, quadratic curves, cubic ones, or all of them
    let sides = random.below(4);
    let curved = sides > 0;
    let mut path = vec![Step::new('M', &on(angles[0], 1.0))];
    for i in 1..count + usize::from(curved) {
        let (from, mut to) = (angles[i - 1], angles[i % count]);
        if i == count {
            to += std::f64::consts::TAU * (angles[count - 1] - angles[0]).signum();
        }
        let ([p, q], half) = (on(to, 1.0), (to - from) / 2.0);
        let side = if half.abs() >= 1.2 {
            0
        } else if sides == 3 {
            random.below(3)
        } else {
            sides
        };
        path.push(match side {
            0 => Step::new('L', &[p, q]),
            1 => {
                let [u, v] = on(from + half, 1.0 / half.cos());
                Step::new('Q', &[u, v, p, q])
            }
            _ => {
                // the cubic curve that is nearest to the part of the ellipse
                let k = 4.0 / 3.0 * (half / 2.0).tan();
                let [a, b] = on(from + k.atan(), k.hypot(1.0));
                let [c, d] = on(to - k.atan(), k.hypot(1.0));
                Step::new('C', &[a, b, c, d, p, q])
            }
        });
    }
    if random.one_in(2) {
        path.push(Step::new('Z', &[]));
    }
    path
}

/// A path with many short sides.
fn many(random: &mut Random, place: &Place) -> Vec<Step> {
    let [mut x, mut y] = place.point(random);
    let mut path = vec![Step::new('M', &[x, y])];
    let size = random.between(0.2, 12.0);
    for _ in 0..20 + random.below(150) {
        x = place.snap((x + random.between(-size, size)).clamp(place.left, place.right.max(place.left)));
        y = place.snap((y + random.between(-size, size)).clamp(place.top, place.bottom.max(place.top)));
        path.push(Step::new('L', &[x, y]));
    }
    path
}

/// Any steps, in one part or more.
fn any(random: &mut Random, place: &Place) -> Vec<Step> {
    let mut path = Vec::new();
    let straight = random.one_in(3);
    for _ in 0..1 + random.below(3) {
        let start = place.point(random);
        path.push(Step::new('M', &start));
        for _ in 0..2 + random.below(6) {
            let [a, b] = place.point(random);
            let [c, d] = place.point(random);
            let [e, f] = place.point(random);
            path.push(match random.below(4) {
                _ if straight => Step::new('L', &[a, b]),
                0 => Step::new('Q', &[a, b, c, d]),
                1 => Step::new('C', &[a, b, c, d, e, f]),
                _ => Step::new('L', &[a, b]),
            });
        }
        if random.one_in(2) {
            path.push(Step::new('Z', &[]));
        }
    }
    path
}
