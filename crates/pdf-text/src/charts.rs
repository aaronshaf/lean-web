//! Flow charts, from what a page paints: the nodes with their texts, and which one comes behind which.
//!
//! A node is a white shape that covers the lines below it, with an outline around it. A line that nobody covers goes from one node to
//! another one, and lines that meet lead to the same node. Which way they go is not asked of the heads of their arrows, for few lines have
//! one: whatever is known of a node or of a line decides about its neighbours, until everything is known (`Ways`), and the heads are held
//! to that. Nothing is guessed: lines that lead to no node, a way out of a question without its answer, or two with the same one are errors.

use anyhow::{Context as _, Result, bail, ensure};

use crate::content::{Glyph, Rule, Shown};
use crate::lines::{is_blank, lines, middle};

/// What a node is, by its shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A box with round sides: where the chart begins, and where it ends.
    Terminal,
    /// A box.
    Step,
    /// A box with double sides, for what another chart says.
    Call,
    /// A box that stands on a corner.
    Question,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Node {
    pub kind: Kind,
    pub place: Rule,
    pub lines: Vec<String>,
}

/// A way out of a node, and the node that it leads to.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Way {
    pub from: usize,
    /// Of a question, the answer that goes this way.
    pub label: Option<String>,
    pub to: usize,
}

/// A chart. Its nodes are in the order in which one reads a page, from the top to the bottom and from the left to the right, and the first one is
/// where it begins.
#[derive(Clone, Debug, PartialEq)]
pub struct Chart {
    pub nodes: Vec<Node>,
    pub ways: Vec<Way>,
}

/// So far apart can two lines be that touch.
const NEAR: f64 = 1.0;

/// A side of a node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    Top,
    Bottom,
    Left,
    Right,
}

/// Where a line touches a node.
#[derive(Clone, Debug)]
struct Port {
    node: usize,
    side: Side,
    at: (f64, f64),
}

/// Lines that touch each other, and the nodes at their ends.
#[derive(Clone, Debug, Default)]
struct Net {
    lines: Vec<Rule>,
    ports: Vec<Port>,
}

/// The head of an arrow: its point, and where it points to.
#[derive(Clone, Copy, Debug)]
struct Head {
    place: Rule,
    /// One of the two is 0, and the other one 1 or -1.
    to: (f64, f64),
}

impl Head {
    /// A shape that is filled and small. Its middle by weight is nearer to its back.
    fn of(outline: &[(f64, f64)]) -> Head {
        let place = bounds(outline);
        let (mut area, mut x, mut y) = (0.0, 0.0, 0.0);
        for (i, a) in outline.iter().enumerate() {
            let b = outline[(i + 1) % outline.len()];
            let cross = a.0 * b.1 - b.0 * a.1;
            area += cross;
            x += (a.0 + b.0) * cross;
            y += (a.1 + b.1) * cross;
        }
        let middle = place.center();
        let (x, y) = (middle.0 - x / (3.0 * area), middle.1 - y / (3.0 * area));
        let to = if x.abs() > y.abs() { (x.signum(), 0.0) } else { (0.0, y.signum()) };
        Head { place, to }
    }

    fn point(&self) -> (f64, f64) {
        let (x, y) = self.place.center();
        let far = |size: f64, to: f64| size / 2.0 * to;
        (x + far(self.place.width(), self.to.0), y + far(self.place.height(), self.to.1))
    }

    /// Whether a place is behind its point.
    fn is_behind(&self, at: (f64, f64)) -> bool {
        let point = self.point();
        (at.0 - point.0) * self.to.0 + (at.1 - point.1) * self.to.1 < -NEAR
    }
}

fn bounds(ends: &[(f64, f64)]) -> Rule {
    let least = |of: fn(&(f64, f64)) -> f64| ends.iter().map(of).fold(f64::MAX, f64::min);
    let most = |of: fn(&(f64, f64)) -> f64| ends.iter().map(of).fold(f64::MIN, f64::max);
    Rule { left: least(|at| at.0), right: most(|at| at.0), top: least(|at| at.1), bottom: most(|at| at.1) }
}

impl Node {
    /// Whether a place is in it. The box around a question has more, and labels stand there.
    fn has(&self, at: (f64, f64)) -> bool {
        let (x, y) = self.place.center();
        let far = (at.0 - x).abs() / self.place.width() + (at.1 - y).abs() / self.place.height();
        self.place.has(at, 0.0) && (self.kind != Kind::Question || far < 0.5)
    }
}

impl Rule {
    fn width(&self) -> f64 {
        self.right - self.left
    }

    fn height(&self) -> f64 {
        self.bottom - self.top
    }

    fn center(&self) -> (f64, f64) {
        ((self.left + self.right) / 2.0, (self.top + self.bottom) / 2.0)
    }

    /// Whether a place is in it, or so near.
    fn has(&self, (x, y): (f64, f64), near: f64) -> bool {
        x > self.left - near && x < self.right + near && y > self.top - near && y < self.bottom + near
    }

    fn touches(&self, other: &Rule, near: f64) -> bool {
        self.left < other.right + near
            && other.left < self.right + near
            && self.top < other.bottom + near
            && other.top < self.bottom + near
    }
}

/// What the shape of a node says that it is, but for `Kind::Call`: its corners, without those that are twice there. One with four corners that are not those
/// of a box and do not stand on a point is none that we know.
fn kind(outline: &[(f64, f64)]) -> Result<Kind> {
    let mut corners: Vec<(f64, f64)> = Vec::new();
    for end in outline {
        if !corners.iter().any(|corner| (corner.0 - end.0).hypot(corner.1 - end.1) < NEAR) {
            corners.push(*end);
        }
    }
    let place = bounds(outline);
    let (x, y) = place.center();
    let is_at = |corner: &(f64, f64), at: (f64, f64)| (corner.0 - at.0).hypot(corner.1 - at.1) < 2.0;
    let points = [(x, place.top), (x, place.bottom), (place.left, y), (place.right, y)];
    let has_all =
        |places: [(f64, f64); 4]| places.iter().all(|at| corners.iter().any(|corner| is_at(corner, *at)));
    let ends = [
        (place.left, place.top),
        (place.right, place.top),
        (place.right, place.bottom),
        (place.left, place.bottom),
    ];
    match corners.len() {
        4 if has_all(points) => Ok(Kind::Question),
        4 if has_all(ends) => Ok(Kind::Step),
        0..=4 => bail!("a shape of a kind that nobody knows, at {x:.0}, {y:.0}"),
        _ => Ok(Kind::Terminal),
    }
}

/// The nodes of a page without their texts, the lines that are seen between them, and the heads of arrows by their points.
fn shapes(shown: &Shown) -> Result<(Vec<Node>, Vec<Rule>, Vec<Head>)> {
    let mut nodes: Vec<Node> = Vec::new();
    let mut seen: Vec<Rule> = Vec::new();
    let mut heads: Vec<Head> = Vec::new();
    for painted in &shown.painted {
        let ends = painted.outlines.concat();
        if ends.len() < 3 {
            continue;
        }
        let place = bounds(&ends);
        let is_thin = place.width().min(place.height()) < 1.5;
        if painted.is_white && painted.is_filled && place.width() > 20.0 && place.height() > 15.0 {
            // It covers what is below it.
            seen = seen.iter().flat_map(|line| cut(line, &place)).collect();
            nodes.push(Node { kind: kind(&ends)?, place, lines: Vec::new() });
        } else if !painted.is_white && is_thin && place.width().max(place.height()) > 2.0 {
            // A line inside of a box is its second side.
            let own = nodes.iter_mut().find(|node| {
                node.kind != Kind::Question
                    && place.height() > place.width()
                    && (node.place.top - place.top).abs() < 2.0
                    && (node.place.bottom - place.bottom).abs() < 2.0
                    && place.left > node.place.left + 1.0
                    && place.right < node.place.right - 1.0
            });
            match own {
                Some(node) => node.kind = Kind::Call,
                None => seen.push(place),
            }
        } else if !painted.is_white
            && [place.width(), place.height()].iter().all(|size| (3.0..8.0).contains(size))
        {
            // Some are filled, and their outline is drawn as well.
            if painted.is_filled {
                heads.push(Head::of(&ends));
            }
        }
    }
    Ok((nodes, seen, heads))
}

/// A line that ends in the head of an arrow goes to where that ends.
fn with_heads(line: &Rule, heads: &[Head]) -> Rule {
    let mut long = *line;
    for head in heads.iter().map(|head| head.place) {
        let (x, y) = line.center();
        if line.is_across() {
            if head.has((line.left, y), NEAR) {
                long.left = long.left.min(head.left);
            }
            if head.has((line.right, y), NEAR) {
                long.right = long.right.max(head.right);
            }
        } else {
            if head.has((x, line.top), NEAR) {
                long.top = long.top.min(head.top);
            }
            if head.has((x, line.bottom), NEAR) {
                long.bottom = long.bottom.max(head.bottom);
            }
        }
    }
    long
}

/// What is seen of a line when a shape is painted over it. A question covers less than the box around it, but the lines that touch it do
/// so at its corners.
fn cut(line: &Rule, shape: &Rule) -> Vec<Rule> {
    if !line.touches(shape, 0.0) {
        return vec![*line];
    }
    let parts = if line.is_across() {
        [
            Rule { right: line.right.min(shape.left), ..*line },
            Rule { left: line.left.max(shape.right), ..*line },
        ]
    } else {
        [
            Rule { bottom: line.bottom.min(shape.top), ..*line },
            Rule { top: line.top.max(shape.bottom), ..*line },
        ]
    };
    let is_there = |part: &Rule| if line.is_across() { part.width() > 1.0 } else { part.height() > 1.0 };
    parts.into_iter().filter(is_there).collect()
}

/// The lines that touch each other, with the nodes that they touch.
fn nets(nodes: &[Node], seen: &[Rule], heads: &[Head]) -> Vec<Net> {
    let mut nets: Vec<Net> = Vec::new();
    for line in seen {
        let (mut own, others): (Vec<Net>, Vec<Net>) =
            nets.into_iter().partition(|net| net.lines.iter().any(|other| meet(line, other, heads)));
        let mut net = own.pop().unwrap_or_default();
        for other in own {
            net.lines.extend(other.lines);
        }
        net.lines.push(*line);
        nets = others;
        nets.push(net);
    }
    for net in &mut nets {
        for line in &net.lines {
            let ends = if line.is_across() {
                let y = line.center().1;
                [(line.left, y), (line.right, y)]
            } else {
                let x = line.center().0;
                [(x, line.top), (x, line.bottom)]
            };
            for at in ends {
                for (node, place) in nodes.iter().map(|node| node.place).enumerate() {
                    if !place.has(at, 1.2) {
                        continue;
                    }
                    let sides = [
                        (Side::Top, (at.1 - place.top).abs()),
                        (Side::Bottom, (at.1 - place.bottom).abs()),
                        (Side::Left, (at.0 - place.left).abs()),
                        (Side::Right, (at.0 - place.right).abs()),
                    ];
                    let nearest = sides.into_iter().min_by(|a, b| a.1.total_cmp(&b.1));
                    let side = nearest.map_or(Side::Top, |(side, _)| side);
                    if !net.ports.iter().any(|port| port.node == node && port.side == side) {
                        net.ports.push(Port { node, side, at });
                    }
                }
            }
        }
    }
    nets
}

/// Whether two lines meet: an end of one is on the other. Lines that cross each other don't, but where the head of an arrow stands at the crossing.
fn meet(a: &Rule, b: &Rule, heads: &[Head]) -> bool {
    let is_end_on = |a: &Rule, b: &Rule| {
        let (x, y) = a.center();
        let ends = if a.is_across() { [(a.left, y), (a.right, y)] } else { [(x, a.top), (x, a.bottom)] };
        ends.iter().any(|end| b.has(*end, NEAR))
    };
    let is_arrow_at = |across: &Rule, down: &Rule| {
        let at = (down.center().0, across.center().1);
        across.is_across()
            && !down.is_across()
            && across.has(at, 0.0)
            && down.has(at, 0.0)
            && heads.iter().any(|head| head.place.has(at, NEAR))
    };
    is_end_on(a, b) || is_end_on(b, a) || is_arrow_at(a, b) || is_arrow_at(b, a)
}

/// Which way each line goes at each node: `true` into the node.
struct Ways<'a> {
    nodes: &'a [Node],
    nets: &'a [Net],
    into: Vec<Vec<Option<bool>>>,
}

impl Ways<'_> {
    fn name(&self, node: usize) -> String {
        self.nodes[node].lines.join(" / ")
    }

    fn set(&mut self, net: usize, port: usize, into: bool) -> Result<bool> {
        let known = &mut self.into[net][port];
        match *known {
            Some(old) => {
                let name = self.name(self.nets[net].ports[port].node);
                ensure!(old == into, "a line goes into `{name}` and out of it");
                Ok(false)
            }
            None => {
                *known = Some(into);
                Ok(true)
            }
        }
    }

    /// The ports of a node, by net and port.
    fn of(&self, node: usize) -> Vec<(usize, usize)> {
        let ports = |(n, net): (usize, &Net)| {
            let own = net.ports.iter().enumerate().filter(|(_, port)| port.node == node);
            own.map(|(p, _)| (n, p)).collect::<Vec<_>>()
        };
        self.nets.iter().enumerate().flat_map(ports).collect()
    }

    /// Those of which nobody knows yet which way they go.
    fn open(&self, ports: &[(usize, usize)]) -> Vec<(usize, usize)> {
        ports.iter().copied().filter(|(n, p)| self.into[*n][*p].is_none()).collect()
    }

    fn known(&self, ports: &[(usize, usize)], into: bool) -> usize {
        ports.iter().filter(|(n, p)| self.into[*n][*p] == Some(into)).count()
    }

    fn solve(&mut self) -> Result<()> {
        // A question with a line above it is entered there, and a terminal has one line: below it where the chart begins.
        for (n, net) in self.nets.iter().enumerate() {
            for (p, port) in net.ports.iter().enumerate() {
                let is_above = |(n, p): &(usize, usize)| self.nets[*n].ports[*p].side == Side::Top;
                match (self.nodes[port.node].kind, port.side) {
                    (Kind::Question, side) if self.of(port.node).iter().any(is_above) => {
                        self.set(n, p, side == Side::Top)?
                    }
                    (Kind::Terminal, side) => self.set(n, p, side != Side::Bottom)?,
                    _ => false,
                };
            }
        }
        loop {
            let mut is_new = false;
            for n in 0..self.nets.len() {
                // Lines that meet go into one node.
                let ports: Vec<(usize, usize)> = (0..self.nets[n].ports.len()).map(|p| (n, p)).collect();
                let (into, out) = (self.known(&ports, true), self.known(&ports, false));
                ensure!(into <= 1, "lines that meet go into {into} nodes");
                ensure!(out < ports.len(), "lines that meet go into no node");
                for (n, p) in self.open(&ports) {
                    if into == 1 {
                        is_new |= self.set(n, p, false)?;
                    } else if out + 1 == ports.len() {
                        is_new |= self.set(n, p, true)?;
                    }
                }
            }
            for node in 0..self.nodes.len() {
                // One line goes out of a box, and two of a question.
                let most = match self.nodes[node].kind {
                    Kind::Step | Kind::Call => 1,
                    Kind::Question => 2,
                    Kind::Terminal => continue,
                };
                let ports = self.of(node);
                let (into, out) = (self.known(&ports, true), self.known(&ports, false));
                ensure!(out <= most, "{out} ways go out of `{}`", self.name(node));
                ensure!(into + most <= ports.len(), "no {most} ways go out of `{}`", self.name(node));
                for (n, p) in self.open(&ports) {
                    if out == most {
                        is_new |= self.set(n, p, true)?;
                    } else if into + most == ports.len() {
                        is_new |= self.set(n, p, false)?;
                    }
                }
            }
            // Nothing is taken for a way in only because it comes from above.
            if !is_new {
                break;
            }
        }
        for (n, net) in self.nets.iter().enumerate() {
            for (p, port) in net.ports.iter().enumerate() {
                let name = self.name(port.node);
                ensure!(self.into[n][p].is_some(), "nobody knows whether a line goes into `{name}`");
                let is_from_a_node = self.into[n].contains(&Some(false));
                ensure!(is_from_a_node, "a line goes into `{name}` and comes from no node");
            }
        }
        Ok(())
    }
}

/// The glyphs of a page, each with whether something has read it.
type Glyphs = Vec<(Glyph, bool)>;

/// The lines of some glyphs.
fn text(glyphs: Vec<Glyph>, shown: &Shown) -> Vec<String> {
    let own = Shown { glyphs, width: shown.width, height: shown.height, ..Shown::default() };
    lines(&own).iter().map(|line| line.text()).collect()
}

/// The charts of a page, from the top to the bottom, and the glyphs that none of them has: titles, and the text around the charts.
pub fn charts(shown: &Shown) -> Result<(Vec<Chart>, Vec<Glyph>)> {
    let (mut nodes, seen, heads) = shapes(shown)?;
    let seen: Vec<Rule> = seen.iter().map(|line| with_heads(line, &heads)).collect();
    let mut glyphs: Glyphs =
        shown.glyphs.iter().filter(|glyph| !is_blank(glyph)).map(|glyph| (glyph.clone(), false)).collect();
    for node in &mut nodes {
        let is_inside = |glyph: &Glyph| node.has((middle(glyph), glyph.base - glyph.size / 4.0));
        let mut own = Vec::new();
        for (glyph, is_read) in glyphs.iter_mut().filter(|(glyph, is_read)| !is_read && is_inside(glyph)) {
            *is_read = true;
            own.push(glyph.clone());
        }
        node.lines = text(own, shown);
    }
    let nets = nets(&nodes, &seen, &heads);
    let nets: Vec<Net> = nets.into_iter().filter(|net| !net.ports.is_empty()).collect();
    let into = nets.iter().map(|net| vec![None; net.ports.len()]).collect();
    let mut ways = Ways { nodes: &nodes, nets: &nets, into };
    ways.solve()?;
    // What is left is labels, beside a way out of a question.
    let mut labels: Vec<(Rule, String, bool)> = Vec::new();
    let left: Vec<Glyph> =
        glyphs.iter().filter(|(_, is_read)| !is_read).map(|(glyph, _)| glyph.clone()).collect();
    let mut others: Vec<Glyph> = left.clone();
    let own = Shown { glyphs: left, width: shown.width, height: shown.height, ..Shown::default() };
    for line in lines(&own) {
        for cell in &line.cells {
            let place = Rule {
                left: cell.left,
                right: cell.right,
                top: line.base - line.size * 0.7,
                bottom: line.base,
            };
            if let label @ ("Yes" | "No") = cell.text.trim() {
                others.retain(|glyph| !place.has((middle(glyph), glyph.base - glyph.size / 4.0), 0.0));
                labels.push((place, label.to_string(), false));
            }
        }
    }
    let mut found: Vec<Way> = Vec::new();
    for (n, net) in nets.iter().enumerate() {
        let to = (0..net.ports.len()).find(|p| ways.into[n][*p] == Some(true));
        let to = net.ports[to.context("lines that lead to no node")?].node;
        for (_, port) in net.ports.iter().enumerate().filter(|(p, _)| ways.into[n][*p] == Some(false)) {
            let label = if nodes[port.node].kind == Kind::Question {
                let far = |place: &Rule| {
                    let x = (place.left - port.at.0).max(port.at.0 - place.right).max(0.0);
                    let y = (place.top - port.at.1).max(port.at.1 - place.bottom).max(0.0);
                    x.hypot(y)
                };
                let nearest =
                    labels.iter_mut().filter(|label| !label.2).min_by(|a, b| far(&a.0).total_cmp(&far(&b.0)));
                let name = nodes[port.node].lines.join(" / ");
                let nearest = nearest.with_context(|| format!("a way out of `{name}` has no label"))?;
                ensure!(far(&nearest.0) < 30.0, "a way out of `{name}` has no label near it");
                nearest.2 = true;
                Some(nearest.1.clone())
            } else {
                None
            };
            found.push(Way { from: port.node, label, to });
        }
    }
    ensure!(labels.iter().all(|label| label.2), "a label is at no way");
    for head in &heads {
        let (n, behind) = behind(head, &nets).context("the head of an arrow is at no line")?;
        let name = |port: &Port| nodes[port.node].lines.join(" / ");
        for (port, into) in nets[n].ports.iter().zip(&ways.into[n]) {
            let is_behind = behind.iter().any(|line| line.has(port.at, NEAR));
            ensure!(!is_behind || *into == Some(false), "an arrow points away from `{}`", name(port));
        }
    }
    let mut charts = Vec::new();
    let begins = |node: usize| nodes[node].kind == Kind::Terminal && !found.iter().any(|way| way.to == node);
    for first in (0..nodes.len()).filter(|node| begins(*node)) {
        let mut own = vec![first];
        let mut next = 0;
        while let Some(node) = own.get(next).copied() {
            for way in found.iter().filter(|way| way.from == node) {
                if !own.contains(&way.to) {
                    own.push(way.to);
                }
            }
            next += 1;
        }
        // Two that stand beside each other are not at the same height to the last digit.
        let row = |node: &usize| (nodes[*node].place.center().1 / 4.0).round() as i64;
        own.sort_by(|a, b| row(a).cmp(&row(b)).then(nodes[*a].place.left.total_cmp(&nodes[*b].place.left)));
        let number = |node: usize| own.iter().position(|other| *other == node);
        let mut own_ways: Vec<Way> = Vec::new();
        for way in &found {
            if let (Some(from), Some(to)) = (number(way.from), number(way.to)) {
                own_ways.push(Way { from, label: way.label.clone(), to });
            }
        }
        own_ways.sort();
        charts.push(Chart { nodes: own.iter().map(|node| nodes[*node].clone()).collect(), ways: own_ways });
    }
    let read: usize = charts.iter().map(|chart: &Chart| chart.nodes.len()).sum();
    if read != nodes.len() {
        let is_read = |node: &&Node| !charts.iter().any(|chart| chart.nodes.contains(node));
        let names: Vec<String> = nodes.iter().filter(is_read).map(|node| node.lines.join(" / ")).collect();
        bail!("{} nodes are in no chart: {names:?}", nodes.len() - read);
    }
    for chart in &charts {
        check(chart)?;
    }
    Ok((charts, others))
}

/// The net that the head of an arrow is on, and the lines that lead to its back: what goes there comes out of all nodes that they touch.
fn behind(head: &Head, nets: &[Net]) -> Option<(usize, Vec<Rule>)> {
    let back = {
        let (x, y) = head.place.center();
        (x - head.place.width() / 2.0 * head.to.0, y - head.place.height() / 2.0 * head.to.1)
    };
    let along = |line: &Rule| line.is_across() == (head.to.0 != 0.0);
    let is_on = |line: &Rule| along(line) && line.has(back, NEAR);
    let n = nets.iter().position(|net| net.lines.iter().any(is_on))?;
    // The line that it is on, up to a little behind its point.
    let point = head.point();
    let point = (point.0 - 2.0 * NEAR * head.to.0, point.1 - 2.0 * NEAR * head.to.1);
    let up_to = |line: &Rule| match head.to {
        (x, _) if x > 0.0 => Rule { right: line.right.min(point.0), ..*line },
        (x, _) if x < 0.0 => Rule { left: line.left.max(point.0), ..*line },
        (_, y) if y > 0.0 => Rule { bottom: line.bottom.min(point.1), ..*line },
        _ => Rule { top: line.top.max(point.1), ..*line },
    };
    let (own, mut others): (Vec<Rule>, Vec<Rule>) = nets[n].lines.iter().partition(|line| is_on(line));
    let mut found: Vec<Rule> = own.iter().map(up_to).collect();
    let mut next = 0;
    while let Some(line) = found.get(next).copied() {
        // Others meet it behind the point, and not at it.
        let is_met = |other: &Rule| {
            let at = if line.is_across() == other.is_across() {
                line.center()
            } else if line.is_across() {
                (other.center().0, line.center().1)
            } else {
                (line.center().0, other.center().1)
            };
            meet(&line, other, &[]) && (next > 0 || head.is_behind(at))
        };
        let (met, left): (Vec<Rule>, Vec<Rule>) = others.into_iter().partition(is_met);
        found.extend(met);
        others = left;
        next += 1;
    }
    Some((n, found))
}

/// Each question has two answers, and every other node one way out but for the ends.
fn check(chart: &Chart) -> Result<()> {
    for (i, node) in chart.nodes.iter().enumerate() {
        let name = node.lines.join(" / ");
        let labels: Vec<Option<&str>> =
            chart.ways.iter().filter(|way| way.from == i).map(|way| way.label.as_deref()).collect();
        let is_right = match node.kind {
            Kind::Question => {
                labels.len() == 2 && labels.contains(&Some("Yes")) && labels.contains(&Some("No"))
            }
            // Where it begins has a way out, and where it ends has none.
            Kind::Terminal => labels.len() == usize::from(i == 0),
            _ => labels.len() == 1,
        };
        ensure!(is_right, "`{name}` has the ways out {labels:?}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use crate::content::Painted;
    use crate::font::Font;

    /// A page that somebody paints: every word is a glyph of its own.
    #[derive(Default)]
    struct Paper(Shown);

    impl Paper {
        fn fill(&mut self, ends: &[(f64, f64)], is_white: bool) -> &mut Paper {
            let outlines = vec![ends.to_vec()];
            self.0.painted.push(Painted {
                outlines,
                is_filled: true,
                has_holes: false,
                width: 0.0,
                is_white,
            });
            self
        }

        /// A line, as a thin shape.
        fn line(&mut self, from: (f64, f64), to: (f64, f64)) -> &mut Paper {
            let (left, right) = (from.0.min(to.0) - 0.2, from.0.max(to.0) + 0.2);
            let (top, bottom) = (from.1.min(to.1) - 0.2, from.1.max(to.1) + 0.2);
            self.fill(&[(left, top), (right, top), (right, bottom), (left, bottom)], false)
        }

        /// The head of an arrow that ends here, coming from this side.
        fn head(&mut self, (x, y): (f64, f64), side: Side) -> &mut Paper {
            let (a, b) = match side {
                Side::Top => ((x - 2.5, y - 5.0), (x + 2.5, y - 5.0)),
                Side::Bottom => ((x - 2.5, y + 5.0), (x + 2.5, y + 5.0)),
                Side::Left => ((x - 5.0, y - 2.5), (x - 5.0, y + 2.5)),
                Side::Right => ((x + 5.0, y - 2.5), (x + 5.0, y + 2.5)),
            };
            self.fill(&[(x, y), a, b], false)
        }

        fn write(&mut self, at: (f64, f64), text: &str) -> &mut Paper {
            let mut left = at.0 - 2.0 * text.len() as f64;
            for word in text.split_inclusive(' ') {
                let right = left + 4.0 * word.len() as f64;
                self.0.glyphs.push(Glyph {
                    text: word.to_string(),
                    left,
                    right,
                    base: at.1,
                    size: 8.0,
                    font: Rc::new(Font::plain("Helvetica")),
                    quarters: 0,
                    is_artifact: false,
                    mark: None,
                });
                left = right;
            }
            self
        }

        /// A shape of 80 by 40 with its middle here, and a text in it.
        fn node(&mut self, kind: Kind, (x, y): (f64, f64), text: &str) -> &mut Paper {
            let (l, r, t, b) = (x - 40.0, x + 40.0, y - 20.0, y + 20.0);
            let ends = match kind {
                Kind::Step | Kind::Call => vec![(l, t), (r, t), (r, b), (l, b)],
                Kind::Question => vec![(x, t), (r, y), (x, b), (l, y)],
                Kind::Terminal => {
                    vec![(l + 9.0, t), (r - 9.0, t), (r, y), (r - 9.0, b), (l + 9.0, b), (l, y)]
                }
            };
            self.fill(&ends, true);
            if kind == Kind::Call {
                self.line((l + 5.0, t), (l + 5.0, b)).line((r - 5.0, t), (r - 5.0, b));
            }
            self.write((x, y + 2.0), text)
        }

        /// The nodes by their texts, each with where it leads to.
        fn charts(&self) -> Result<Vec<Vec<String>>> {
            let own = |chart: Chart| {
                let node = |i: usize| chart.nodes[i].lines.join(" ");
                let ways = |i: usize| {
                    let own = chart.ways.iter().filter(move |way| way.from == i);
                    let to =
                        own.map(|way| format!(" {}> {}", way.label.as_deref().unwrap_or("-"), node(way.to)));
                    to.collect::<String>()
                };
                (0..chart.nodes.len())
                    .map(|i| format!("{:?} {}{}", chart.nodes[i].kind, node(i), ways(i)))
                    .collect()
            };
            Ok(charts(&self.0)?.0.into_iter().map(own).collect())
        }
    }

    /// A loop: the long line in the middle is painted first, and the boxes cover it.
    fn looping() -> Paper {
        let mut paper = Paper::default();
        paper
            .line((100.0, 40.0), (100.0, 400.0))
            .line((140.0, 220.0), (200.0, 220.0))
            .line((200.0, 90.0), (200.0, 220.0))
            .line((100.0, 90.0), (200.0, 90.0))
            .node(Kind::Terminal, (100.0, 40.0), "Go")
            .node(Kind::Step, (100.0, 130.0), "K = K + 1")
            .node(Kind::Question, (100.0, 220.0), "K = 3 ?")
            .node(Kind::Call, (100.0, 310.0), "Next(K)")
            .node(Kind::Terminal, (100.0, 400.0), "Done")
            .write((150.0, 216.0), "No")
            .write((110.0, 250.0), "Yes")
            .write((60.0, 450.0), "Figure 1");
        paper
    }

    /// spec 004 FR25, spec 066 FR18: a chart is read from its shapes, whatever covers the lines, and what it does not have is given back.
    #[test]
    fn charts_are_read_from_what_is_painted() {
        let paper = looping();
        let expected = [
            "Terminal Go -> K = K + 1",
            "Step K = K + 1 -> K = 3 ?",
            "Question K = 3 ? No> K = K + 1 Yes> Next(K)",
            "Call Next(K) -> Done",
            "Terminal Done",
        ];
        assert_eq!(paper.charts().unwrap(), [expected]);
        let others: String = charts(&paper.0).unwrap().1.into_iter().map(|glyph| glyph.text).collect();
        assert_eq!(others, "Figure 1");
        assert_eq!(Paper::default().charts().unwrap(), Vec::<Vec<String>>::new());
    }

    /// spec 004 FR25: lines that only cross each other do not meet, but where the head of an arrow is, and an arrow holds the way that a line goes.
    #[test]
    fn heads_say_where_lines_lead() {
        let with = |x: f64, y: f64, side: Side| {
            let mut paper = looping();
            paper.head((x, y), side);
            paper.charts().map(|charts| charts[0].len()).map_err(|why| format!("{why:#}"))
        };
        assert_eq!(with(100.0, 90.0, Side::Right), Ok(5));
        assert_eq!(with(100.0, 380.0, Side::Top), Ok(5));
        assert_eq!(with(100.0, 332.0, Side::Bottom).unwrap_err(), "an arrow points away from `Done`");
        assert_eq!(with(300.0, 300.0, Side::Top).unwrap_err(), "the head of an arrow is at no line");
        // A line from the side that goes over the one in the middle.
        let mut paper = Paper::default();
        paper
            .line((100.0, 40.0), (100.0, 240.0))
            .line((60.0, 140.0), (200.0, 140.0))
            .line((200.0, 140.0), (200.0, 220.0))
            .line((60.0, 140.0), (60.0, 60.0))
            .node(Kind::Terminal, (100.0, 40.0), "A")
            .node(Kind::Terminal, (100.0, 240.0), "B")
            .node(Kind::Terminal, (200.0, 240.0), "C");
        assert!(paper.charts().is_err());
        paper.head((100.0, 140.0), Side::Right);
        assert!(paper.charts().unwrap_err().to_string().contains("2 nodes"));
    }

    /// spec 004 FR25: two boxes with two lines between them say nothing of where one goes, and nobody guesses. A shape that is no box is none.
    #[test]
    fn nothing_is_guessed() {
        let mut paper = Paper::default();
        paper
            .line((80.0, 60.0), (80.0, 200.0))
            .line((120.0, 60.0), (120.0, 200.0))
            .node(Kind::Step, (100.0, 60.0), "A")
            .node(Kind::Step, (100.0, 200.0), "B");
        assert_eq!(paper.charts().unwrap_err().to_string(), "nobody knows whether a line goes into `A`");
        let mut paper = looping();
        paper.fill(&[(300.0, 100.0), (380.0, 100.0), (360.0, 140.0), (280.0, 140.0)], true);
        assert!(paper.charts().unwrap_err().to_string().starts_with("a shape of a kind that nobody knows"));
    }

    /// spec 004 FR25: what is no chart is refused: an answer that is missing or that is there twice, a line that ends nowhere, and two ways out of
    /// a box.
    #[test]
    fn what_is_no_chart_is_refused() {
        let without = |text: &str, other: Option<&str>| {
            let mut paper = looping();
            let place = paper.0.glyphs.iter().position(|glyph| glyph.text == text).unwrap();
            match other {
                Some(other) => paper.0.glyphs[place].text = other.to_string(),
                None => drop(paper.0.glyphs.remove(place)),
            }
            paper.charts().is_err()
        };
        assert!(without("No", None) && without("Yes", Some("No")) && without("No", Some("Perhaps")));
        let mut paper = looping();
        paper.line((140.0, 130.0), (190.0, 130.0));
        assert!(paper.charts().is_err());
        let mut paper = looping();
        paper
            .line((60.0, 130.0), (20.0, 130.0))
            .line((20.0, 130.0), (20.0, 400.0))
            .line((20.0, 400.0), (60.0, 400.0));
        assert!(paper.charts().is_err());
    }
}
