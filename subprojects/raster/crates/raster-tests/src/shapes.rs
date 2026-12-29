//! What is drawn by chance: few and many corners, straight and curved sides, inside of the area and beyond it, on the grid
//! of pixels and off it; filled, and stroked with pens of all kinds.

use crate::random::Random;
use crate::scene::{CAPS, Call, Image, JOINS, Scene, Stroke};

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
    /// Somewhere around an area, given by its edges.
    fn new(random: &mut Random, [x0, y0, x1, y1]: [f64; 4]) -> Self {
        let (width, height) = (x1 - x0, y1 - y0);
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
        let (left, right) = (x0 - around(random), x1 + around(random));
        let (top, bottom) = (y0 - around(random), y1 + around(random));
        // Skia gives up on numbers that are close to the largest ones.
        if random.one_in(200) {
            let far = 10_f64.powf(random.between(3.0, 38.4));
            return Self { left: -far, right: far, top: -far, bottom: far, grid: None };
        }
        // Some are small.
        if random.one_in(4) {
            let (x, y) = (random.between(x0, x1), random.between(y0, y1));
            let size = random.between(0.1, 6.0_f64.min(width.max(height)));
            return Self { left: x - size, right: x + size, top: y - size, bottom: y + size, grid };
        }
        Self { left, right, top, bottom, grid }
    }

    /// All of an area.
    fn inside(width: f64, height: f64) -> Self {
        Self { left: 0.0, right: width, top: 0.0, bottom: height, grid: None }
    }

    /// How large it is.
    fn extent(&self) -> f64 {
        (self.right - self.left).abs().max((self.bottom - self.top).abs())
    }

    fn snap(&self, x: f64) -> f64 {
        self.grid.map_or(x, |grid| (x * grid).round() / grid)
    }

    fn point(&self, random: &mut Random) -> [f64; 2] {
        [self.snap(random.between(self.left, self.right)), self.snap(random.between(self.top, self.bottom))]
    }
}

/// How many kinds of scenes there are.
#[cfg(test)]
pub const KINDS: usize = 19;

/// A scene, and what kind it is.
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
    let area = (width as f64, height as f64);
    let (kind, image, path) = if random.one_in(5) {
        let (kind, image, path) = image(random, area);
        (kind, Some(image), path)
    } else {
        let (kind, path) = canvas(random, area);
        (kind, None, path)
    };
    (if wide { "beyond 8191 pixels" } else { kind }, Scene { width, height, image, path })
}

/// A path, and what kind it is.
fn outline(random: &mut Random, place: &Place) -> (&'static str, Vec<Call>) {
    match random.below(15) {
        0 => ("rectangles, or almost", rectangle(random, place)),
        1 | 2 => ("round, or with corners on an ellipse", round(random, place)),
        3 => ("many short sides", many(random, place)),
        4..=7 => ("arcs and whole shapes", arcs(random, place)),
        8 => ("lines", lines(random, place)),
        _ => ("any steps", any(random, place)),
    }
}

/// What a script draws on a canvas of this size.
fn canvas(random: &mut Random, (width, height): (f64, f64)) -> (&'static str, Vec<Call>) {
    if random.one_in(30) {
        return ("strokes far out", far_out(random, width, height));
    }
    let matrix = random.one_in(4).then(|| matrix(random, width, height));
    let place = Place::new(random, before(matrix, width, height));
    let (mut kind, mut path) = outline(random, &place);
    if matrix.is_some() {
        kind = "under a matrix";
    }
    let more = random.one_in(if matrix.is_some() { 3 } else { 12 });
    // Each side of a curve that is so much larger than the area has millions of pieces, which take half a minute, and each dash
    // on it has them again.
    let curved = !path.iter().all(|call| matches!(call.name, "M" | "L" | "Z" | "rect"));
    let is_heavy = curved && place.extent() > 1e5;
    let stroked = random.one_in(if is_heavy { 20 } else { 2 });
    if more {
        kind = "several on one canvas";
        path = if matrix.is_some() && random.one_in(2) {
            counted(random, before(matrix, width, height))
        } else {
            several(random, &place, path)
        };
    }
    if random.one_in(40) {
        // the path ends with a `moveTo` that a matrix can take beyond all numbers
        let far = |random: &mut Random| random.between(-1.0, 1.0) * 10_f64.powf(random.between(20.0, 38.5));
        path.push(Call::new("M", &[far(random), far(random)]));
    }
    if stroked {
        path.push(Call::new("stroke", &[]));
        if random.one_in(12) {
            path.push(finish(random));
        }
        let (what, mut pen) = pen(random, &place, !is_heavy);
        kind = what;
        pen.extend(path);
        path = pen;
    } else {
        path.push(finish(random));
    }
    if random.one_in(10) {
        kind = "rectangles by one call";
        let count = 1 + random.below(3);
        for _ in 0..count {
            let i = random.below(path.len() + 1);
            path.insert(i, at_once(random, &place));
        }
    }
    if let Some(matrix) = matrix {
        path.insert(0, Call::new("setTransform", &matrix));
    }
    if random.one_in(12) {
        kind = "matrices that change";
        for _ in 0..1 + random.below(4) {
            let i = random.below(path.len() + 1);
            path.insert(i, change(random, width, height));
        }
    }
    if random.one_in(100) {
        // a number that is none, which makes a canvas pass over the call
        let i = random.below(path.len());
        let count = path[i].numbers.len();
        if count > 0 {
            let j = random.below(count);
            path[i].numbers[j] = [f64::INFINITY, f64::NEG_INFINITY, f64::NAN][random.below(3)];
        }
    }
    (kind, path)
}

/// Fills or strokes the path that is there.
fn finish(random: &mut Random) -> Call {
    match random.below(5) {
        0 => Call::new("fill", &[]),
        1 | 2 => Call::word("fill", "nonzero"),
        3 => Call::word("fill", "evenodd"),
        _ => Call::new("stroke", &[]),
    }
}

/// A rectangle that is drawn or cleared without a path.
fn at_once(random: &mut Random, place: &Place) -> Call {
    let ([x, y], [a, b]) = (place.point(random), place.point(random));
    let side = |random: &mut Random, size: f64| if random.one_in(12) { 0.0 } else { size };
    let (width, height) = (side(random, a - x), side(random, b - y));
    Call::new(["fillRect", "strokeRect", "strokeRect", "clearRect"][random.below(4)], &[x, y, width, height])
}

/// A call that changes the matrix, or keeps the state, or brings an old one back, or has the canvas drawn.
fn change(random: &mut Random, width: f64, height: f64) -> Call {
    let six = matrix(random, width, height);
    match random.below(12) {
        0 | 1 => Call::new("scale", &[six[0], six[3]]),
        2 | 3 => Call::new("rotate", &[random.between(-7.0, 7.0)]),
        4 | 5 => Call::new("translate", &six[4..]),
        6 => Call::new("transform", &six),
        7 => Call::new("setTransform", &six),
        8 => Call::new("resetTransform", &[]),
        9 => Call::new("save", &[]),
        10 => Call::new("restore", &[]),
        _ => Call::new("getImageData", &[]),
    }
}

/// How wide a line is: most are as wide as something in the area, many are a pixel or less.
fn breadth(random: &mut Random, extent: f64) -> f64 {
    let wide = match random.below(10) {
        0 | 1 => 1.0,
        2..=4 => random.between(0.0, 1.2),
        5 => [0.5, 2.0, 3.0, 4.0][random.below(4)],
        6 => 10_f64.powf(random.between(-6.0, 2.5)),
        7 => random.between(1.0, 60.0),
        _ => random.between(1.0, 12.0),
    };
    // what a matrix makes smaller or larger, too
    if random.one_in(4) { wide * extent / 40.0 } else { wide }
}

/// Dashes for a path of this extent, few enough to be drawn in a moment.
fn dashes(random: &mut Random, extent: f64) -> Vec<f64> {
    let least = extent / 300.0;
    let whole = random.one_in(3);
    let count = if random.one_in(2) { 2 } else { 1 + random.below(5) };
    let mut dashes: Vec<f64> = (0..count)
        .map(|_| {
            let length = random.between(least, least + 12.0);
            if whole { length.ceil() } else { length }
        })
        .collect();
    if random.one_in(6) {
        // some without length, which only the ends of the pen show
        let i = random.below(count);
        dashes[i] = 0.0;
    }
    if count == 2 && random.one_in(3) {
        dashes[1] = dashes[0];
    }
    dashes
}

/// A stroke so far from the origin that the numbers there are a quarter of a pixel to 32 pixels apart, under a matrix that brings it into
/// the area. The points, the pen and the edges of the area are all among these few numbers, so that what Skia computes with them is
/// often exactly on an edge.
fn far_out(random: &mut Random, width: f64, height: f64) -> Vec<Call> {
    let apart = [0.25, 0.5, 1.0, 1.0, 1.0, 2.0, 32.0][random.below(7)];
    let whole = |random: &mut Random, low: f64, high: f64| apart * random.between(low, high).round();
    let (left, top) = (whole(random, 8_388_608.0, 9_437_184.0), whole(random, 8_388_608.0, 9_437_184.0));
    let (pen, join, limit) =
        (whole(random, 1.0, 9.0), JOINS[random.below(3)], [1.0, 2.0, 4.0][random.below(3)]);
    let mut calls = vec![
        Call::new("setTransform", &[1.0, 0.0, 0.0, 1.0, -left, -top]),
        Call::new("lineWidth", &[pen]),
        Call::word("lineJoin", join),
        Call::new("miterLimit", &[limit]),
        Call::word("lineCap", CAPS[random.below(3)]),
    ];
    let near = |random: &mut Random| {
        [
            left + whole(random, -2.0, 14.0_f64.min(width / apart) + 2.0),
            top + whole(random, -2.0, 14.0_f64.min(height / apart) + 2.0),
        ]
    };
    let [x, y] = near(random);
    if random.one_in(2) {
        // some with a side that ends as far from the area as the pen draws, or one step from there
        let reach = pen / 2.0 * if join == "miter" { limit } else { 1.0 };
        let (long, wide, high) =
            (whole(random, 1.0, 40.0), whole(random, 1.0, 40.0), whole(random, 1.0, 40.0));
        let step = whole(random, -1.4, 1.4);
        calls.push(Call::new("setLineDash", &[whole(random, 1.0, 60.0), whole(random, 1.0, 60.0)]));
        let end = if random.one_in(2) { left - reach + step - long } else { left + width + reach + step };
        if random.one_in(2) {
            calls.push(Call::new("strokeRect", &[end, y, long, high]));
        } else {
            let end = if random.one_in(2) { end } else { x };
            calls.push(Call::new("strokeRect", &[end, top - reach + step - high, wide, high]));
        }
        return calls;
    }
    calls.push(Call::new("M", &[x, y]));
    for _ in 0..1 + random.below(2) {
        let points: Vec<f64> = (0..1 + random.below(3)).flat_map(|_| near(random)).collect();
        calls.push(Call::new(["L", "Q", "C"][points.len() / 2 - 1], &points));
    }
    calls.push(Call::new("stroke", &[]));
    calls
}

/// The calls that choose a pen, which can have dashes or not, and what is special about it.
fn pen(random: &mut Random, place: &Place, dashed: bool) -> (&'static str, Vec<Call>) {
    let extent = place.extent();
    let width = breadth(random, extent.min(1e4));
    let mut kind = if width <= 1.0 { "thin strokes" } else { "strokes" };
    let mut calls = vec![Call::new("lineWidth", &[width])];
    if random.one_in(2) {
        calls.push(Call::word("lineCap", CAPS[random.below(3)]));
    }
    if random.one_in(2) {
        calls.push(Call::word("lineJoin", JOINS[random.below(3)]));
    }
    if random.one_in(4) {
        let limit = if random.one_in(3) { random.between(0.0, 2.0) } else { random.between(1.0, 30.0) };
        calls.push(Call::new("miterLimit", &[limit]));
    }
    if dashed && random.one_in(3) {
        kind = "dashes";
        calls.push(Call::new("setLineDash", &dashes(random, extent)));
        if random.one_in(2) {
            calls.push(Call::new("lineDashOffset", &[random.between(-60.0, 60.0)]));
        }
    }
    (kind, calls)
}

/// An SVG image, whose lengths are all in 1024ths of a pixel, so that nobody has to round them.
fn image(random: &mut Random, (width, height): (f64, f64)) -> (&'static str, Image, Vec<Call>) {
    let small = |random: &mut Random| [-2.0, -1.0, 1.0, 1.0, 2.0, 3.0][random.below(6)];
    let matrix = random.one_in(3).then(|| {
        let (a, b, x, y) =
            (small(random), small(random), random.between(0.0, width), random.between(0.0, height));
        match random.below(4) {
            0 => [1.0, 0.0, 0.0, 1.0, x, y],
            1 => [a, 0.0, 0.0, b, x, y],
            2 => [0.0, a, b, 0.0, x, y],
            _ => [a, small(random) - 1.0, small(random) - 1.0, b, x, y],
        }
    });
    let place = Place::new(random, before(matrix, width, height));
    let has_place = |call: &Call| {
        matches!(call.name, "M" | "L" | "Q" | "C" | "Z") && call.numbers.iter().all(|x| x.abs() < 16384.0)
    };
    // An image has only the plain steps, and begins with a `moveTo`.
    let mut path = loop {
        let place = if place.right.abs().max(place.bottom.abs()) < 16000.0 {
            &place
        } else {
            &Place::inside(width, height)
        };
        let (_, path) = outline(random, place);
        if path[0].name == "M" && path.iter().all(has_place) {
            break path;
        }
    };
    if random.one_in(6) {
        let ([x, y], [a, b]) =
            (path[0].numbers[..2].try_into().unwrap_or([0.0; 2]), Place::inside(width, height).point(random));
        path = vec![Call::new("rect", &[x.min(a), y.min(b), (x - a).abs(), (y - b).abs()])];
    }
    let fine = |x: f64| (x * 1024.0).round();
    for number in path.iter_mut().flat_map(|call| &mut call.numbers) {
        *number = fine(*number);
    }
    let matrix = matrix.map(|[a, b, c, d, x, y]| [a, b, c, d, fine(x), fine(y)]);
    let aliased = !random.one_in(3);
    let stroke = random.one_in(2).then(|| {
        let extent = place.extent().min(4000.0);
        Stroke {
            width: fine(breadth(random, 40.0)).max(1.0),
            miter_limit: 1.0 + (random.between(0.0, 40.0)).round() / 4.0,
            cap: CAPS[random.below(3)],
            join: JOINS[random.below(3)],
            offset: fine(random.between(-60.0, 60.0)),
            dashes: if random.one_in(3) {
                dashes(random, extent).into_iter().map(fine).collect()
            } else {
                Vec::new()
            },
        }
    });
    let kind = match (aliased, &stroke) {
        (true, None) => "without antialiasing",
        (true, Some(stroke)) if stroke.dashes.is_empty() => "strokes without antialiasing",
        (true, Some(_)) => "dashes without antialiasing",
        (false, _) => "images with antialiasing",
    };
    (kind, Image { aliased, even_odd: random.one_in(3), matrix, stroke }, path)
}

/// Lines that go one way only, or a few, which have their own way through a canvas and through Skia.
fn lines(random: &mut Random, place: &Place) -> Vec<Call> {
    let mut path = Vec::new();
    for i in 0..if random.one_in(3) { 1 + random.below(3) } else { 1 } {
        let ([x, y], [mut a, mut b]) = (place.point(random), place.point(random));
        match random.below(5) {
            0 | 1 => a = x,
            2 => b = y,
            _ => (),
        }
        if random.one_in(20) {
            [a, b] = [x, y];
        }
        if random.one_in(20) {
            // so far away that a pen with dashes has too many of them
            a = random.between(-1.0, 1.0) * 10_f64.powf(random.between(5.0, 38.5));
        }
        path.push(Call::new(if i == 0 || random.one_in(2) { "M" } else { "L" }, &[x, y]));
        path.push(Call::new("L", &[a, b]));
    }
    if random.one_in(8) {
        path.push(Call::new("Z", &[]));
    }
    path
}

/// More than one path on a canvas: this one again, as it is after it was filled or made anew, or others before it. A canvas
/// looks at the first six paths that are not convex more closely, but for small ones that may be drawn again.
fn several(random: &mut Random, place: &Place, path: Vec<Call>) -> Vec<Call> {
    let again = random.one_in(4);
    let mut calls = Vec::new();
    for _ in 0..1 + random.below(8) {
        if again {
            calls.push(finish(random));
            continue;
        }
        let mut other = match random.below(4) {
            0 => path.clone(),
            1 => round(random, place),
            _ => any(random, place),
        };
        // The first `moveTo` is not the only way to begin on what `beginPath` leaves.
        if other[0].name == "M" {
            match random.below(4) {
                0 => other[0].name = "L",
                1 => other.insert(1, Call::new("Z", &[])),
                _ => (),
            }
        }
        calls.extend(other);
        calls.push(finish(random));
        // Without it the path goes on.
        if !random.one_in(6) {
            calls.push(Call::new("beginPath", &[]));
        }
    }
    if again {
        return path.into_iter().chain(calls).collect();
    }
    calls.extend(path);
    calls
}

/// About as many paths as a canvas counts that are not convex, and then one of which rounding decides whether it is, so that
/// the matrix can change the answer. A canvas asks before the matrix as long as it counts, and Skia after it from then on.
fn counted(random: &mut Random, [x0, y0, x1, y1]: [f64; 4]) -> Vec<Call> {
    let mut calls = Vec::new();
    for i in 0..4 + random.below(4) {
        // Two thin arms, which leave most of the area as it is. One below 64 may not count: the first path, mostly.
        let size = if random.one_in(if i == 0 { 2 } else { 8 }) {
            random.between(4.0, 63.0)
        } else {
            random.between(65.0, 300.0)
        };
        let (x, y) = (random.between(x0 - size, x1), random.between(y0 - size, y1));
        let mut corners = [[x, y], [x + size, y], [x + size / 64.0, y + size / 64.0], [x, y + size]];
        corners.rotate_left(random.below(4));
        let mut path = polygon(&corners);
        match random.below(3) {
            0 => path[0].name = "L",
            1 => path.insert(1, Call::new("Z", &[])),
            _ => (),
        }
        calls.extend(path);
        calls.extend([finish(random), Call::new("beginPath", &[])]);
    }
    // A point on a side of a convex shape is beside it by the last bit, on either side.
    let on = |random: &mut Random| [random.between(x0, x1), random.between(y0, y1)];
    let mut corners = vec![on(random), on(random), on(random)];
    let part = random.between(0.1, 0.9);
    let ([a, b], [c, d]) = (corners[0], corners[1]);
    corners.insert(1, [a + (c - a) * part, b + (d - b) * part]);
    calls.extend(polygon(&corners));
    calls
}

/// The six numbers of a matrix for an area of this size: it scales, moves, turns, does all of that and more, or has no
/// inverse.
fn matrix(random: &mut Random, width: f64, height: f64) -> [f64; 6] {
    let scale = |random: &mut Random| {
        let size = if random.one_in(3) {
            [0.25, 0.5, 1.5, 2.0, 3.0][random.below(5)]
        } else {
            random.between(0.05, 6.0)
        };
        if random.one_in(4) { -size } else { size }
    };
    let [x, y] = [random.between(-width, width), random.between(-height, height)];
    let (sx, sy) = (scale(random), scale(random));
    match random.below(10) {
        0 => [sx, 0.0, 0.0, sx, 0.0, 0.0],
        1 => [sx, 0.0, 0.0, sy, x, y],
        2 => [1.0, 0.0, 0.0, 1.0, x.round(), y.round()],
        3 => [1.0, 0.0, 0.0, 1.0, x, y],
        4 => [0.0, sx, sy, 0.0, x, y],
        5 | 6 => {
            let (sin, cos) = random.between(0.0, std::f64::consts::TAU).sin_cos();
            // around the middle of the area
            let (u, v) = (width / 2.0, height / 2.0);
            [
                sx * cos,
                sx * sin,
                -sy * sin,
                sy * cos,
                u - sx * cos * u + sy * sin * v,
                v - sx * sin * u - sy * cos * v,
            ]
        }
        7 | 8 => [sx, scale(random) / 2.0, scale(random) / 2.0, sy, x, y],
        _ => match random.below(4) {
            0 => [0.0, 0.0, 0.0, sy, x, y],
            1 => [sx, sy, sx, sy, x, y],
            2 => [0.0; 6],
            // almost none
            _ => [sx * 1e-20, 0.0, 0.0, sy * 1e-20, x, y],
        },
    }
}

/// The edges of the area as it is before the matrix, or of what is around that.
fn before(matrix: Option<[f64; 6]>, width: f64, height: f64) -> [f64; 4] {
    let Some([a, b, c, d, e, f]) = matrix else { return [0.0, 0.0, width, height] };
    let det = a * d - b * c;
    if det.abs() < 1e-9 {
        return [0.0, 0.0, width, height];
    }
    let corners = [[0.0, 0.0], [width, 0.0], [width, height], [0.0, height]]
        .map(|[x, y]| [(d * (x - e) - c * (y - f)) / det, (a * (y - f) - b * (x - e)) / det]);
    let least = |i: usize| corners.iter().map(|corner| corner[i]).fold(f64::INFINITY, f64::min);
    let most = |i: usize| corners.iter().map(|corner| corner[i]).fold(f64::NEG_INFINITY, f64::max);
    [least(0), least(1), most(0), most(1)]
}

/// A rectangle, or something near one.
fn rectangle(random: &mut Random, place: &Place) -> Vec<Call> {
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
        path.push(Call::new("L", &corners[0]));
    }
    if random.one_in(2) {
        path.push(Call::new("Z", &[]));
    }
    path
}

fn polygon(corners: &[[f64; 2]]) -> Vec<Call> {
    corners.iter().enumerate().map(|(i, p)| Call::new(if i == 0 { "M" } else { "L" }, p)).collect()
}

/// A shape that turns one way only: a polygon in an ellipse, with straight sides or curves around it.
fn round(random: &mut Random, place: &Place) -> Vec<Call> {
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
    let mut path = vec![Call::new("M", &on(angles[0], 1.0))];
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
            0 => Call::new("L", &[p, q]),
            1 => {
                let [u, v] = on(from + half, 1.0 / half.cos());
                Call::new("Q", &[u, v, p, q])
            }
            _ => {
                // the cubic curve that is nearest to the part of the ellipse
                let k = 4.0 / 3.0 * (half / 2.0).tan();
                let [a, b] = on(from + k.atan(), k.hypot(1.0));
                let [c, d] = on(to - k.atan(), k.hypot(1.0));
                Call::new("C", &[a, b, c, d, p, q])
            }
        });
    }
    if random.one_in(2) {
        path.push(Call::new("Z", &[]));
    }
    path
}

/// A path with many short sides.
fn many(random: &mut Random, place: &Place) -> Vec<Call> {
    let [mut x, mut y] = place.point(random);
    let mut path = vec![Call::new("M", &[x, y])];
    let size = random.between(0.2, 12.0);
    for _ in 0..20 + random.below(150) {
        x = place.snap((x + random.between(-size, size)).clamp(place.left, place.right.max(place.left)));
        y = place.snap((y + random.between(-size, size)).clamp(place.top, place.bottom.max(place.top)));
        path.push(Call::new("L", &[x, y]));
    }
    path
}

/// Any steps, in one part or more.
fn any(random: &mut Random, place: &Place) -> Vec<Call> {
    let mut path = Vec::new();
    let straight = random.one_in(3);
    for _ in 0..1 + random.below(3) {
        let mut here = place.point(random);
        path.push(Call::new("M", &here));
        for _ in 0..2 + random.below(6) {
            let [[a, b], [c, d], [e, f]] = bend(random, place, here);
            let call = match random.below(4) {
                _ if straight => Call::new("L", &[a, b]),
                0 => Call::new("Q", &[a, b, c, d]),
                1 => Call::new("C", &[a, b, c, d, e, f]),
                _ => Call::new("L", &[a, b]),
            };
            here = call.numbers[call.numbers.len() - 2..].try_into().unwrap_or(here);
            path.push(call);
        }
        if random.one_in(2) {
            path.push(Call::new("Z", &[]));
        }
    }
    path
}

/// The points of a curve after its start. Some curves have a point on another one or next to it, where they have no direction
/// at an end or turn around in one place, and some have all points on one line, or next to it, where they come back.
fn bend(random: &mut Random, place: &Place, start: [f64; 2]) -> [[f64; 2]; 3] {
    let mut points = [start, place.point(random), place.point(random), place.point(random)];
    let near = |random: &mut Random| {
        if random.one_in(2) {
            0.0
        } else {
            random.between(-1.0, 1.0) * 10_f64.powf(random.between(-6.0, 0.0))
        }
    };
    if random.one_in(6) {
        let along = [points[1][0] - start[0], points[1][1] - start[1]];
        for point in &mut points[2..] {
            let part = random.between(-2.0, 2.0);
            *point = [start[0] + part * along[0] + near(random), start[1] + part * along[1] + near(random)];
        }
    }
    if random.one_in(4) {
        let [x, y] = points[random.below(4)];
        points[1 + random.below(3)] = [x + near(random), y + near(random)];
    }
    [points[1], points[2], points[3]]
}

/// An angle, on an axis or beside one as often as anywhere.
fn angle(random: &mut Random) -> f64 {
    let axis = random.between(-6.5, 6.5).round() * std::f64::consts::FRAC_PI_2;
    match random.below(8) {
        0..=2 => axis,
        3 => axis + random.between(-1.0, 1.0) * 10_f64.powf(random.between(-8.0, -1.0)),
        4 => random.between(-1.0, 1.0) * 10_f64.powf(random.between(1.0, 9.0)),
        _ => random.between(-7.0, 7.0),
    }
}

/// A radius: most are as long as something in the area, and some are none, or tiny, or less than none.
fn radius(random: &mut Random, place: &Place, most: f64) -> f64 {
    match random.below(20) {
        0 | 1 => 0.0,
        2 => 10_f64.powf(random.between(-9.0, 0.5)),
        3 => random.between(0.0, 4.0 * most),
        4 if random.one_in(4) => -random.between(0.0, most),
        _ => place.snap(random.between(0.0, most)),
    }
}

/// Arcs, ellipses, rectangles and round ones, alone or with other steps.
fn arcs(random: &mut Random, place: &Place) -> Vec<Call> {
    let (width, height) = ((place.right - place.left).abs() / 2.0, (place.bottom - place.top).abs() / 2.0);
    let back = |random: &mut Random| if random.one_in(2) { 1.0 } else { 0.0 };
    let mut path = Vec::new();
    let count = if random.one_in(2) { 1 } else { 1 + random.below(6) };
    for _ in 0..count {
        let [a, b] = place.point(random);
        let [c, d] = place.point(random);
        let [e, f] = place.point(random);
        path.push(match random.below(16) {
            0..=3 => {
                let radius = radius(random, place, width.min(height));
                let start = angle(random);
                let stop = if random.one_in(12) { start } else { angle(random) };
                Call::new("arc", &[a, b, radius, start, stop, back(random)])
            }
            4..=6 => {
                let (rx, ry) = (radius(random, place, width), radius(random, place, height));
                let turn = if random.one_in(3) { 0.0 } else { angle(random) };
                let start = angle(random);
                let stop = if random.one_in(12) { start } else { angle(random) };
                Call::new("ellipse", &[a, b, rx, ry, turn, start, stop, back(random)])
            }
            7..=9 => Call::new("arcTo", &[a, b, c, d, radius(random, place, width)]),
            10 | 11 => {
                let (w, h) =
                    (if random.one_in(8) { 0.0 } else { c - a }, if random.one_in(8) { 0.0 } else { d - b });
                if random.one_in(2) {
                    Call::new("rect", &[a, b, w, h])
                } else {
                    let mut numbers = vec![a, b, w, h];
                    let circles = random.one_in(2);
                    // no radius and five are errors
                    let count = if random.one_in(30) { 5 * random.below(2) } else { 1 + random.below(4) };
                    for _ in 0..count {
                        let [rx, ry] = [radius(random, place, w.abs()), radius(random, place, h.abs())];
                        numbers.extend([rx, if circles { rx } else { ry }]);
                    }
                    Call::new("roundRect", &numbers)
                }
            }
            12 => Call::new("M", &[a, b]),
            13 => Call::new("L", &[a, b]),
            14 if random.one_in(2) => Call::new("Q", &[a, b, c, d]),
            14 => Call::new("C", &[a, b, c, d, e, f]),
            _ => Call::new("Z", &[]),
        });
    }
    if random.one_in(3) {
        path.push(Call::new("Z", &[]));
    }
    path
}
