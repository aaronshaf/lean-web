//! Programs about garbage collection (spec 013 FR5, spec 004 FR6): objects that hold each other in every way there is, weak
//! collections among them, and which of them are still there when the ways to them go, one after the other. The engines collect
//! all that nothing leads to when they are told to, and so does the semantics' test host.

use numbers::Random;

use crate::PRELUDE;
use crate::compare::LATER;
use crate::tree::{Kind, Node, Part};

/// Whether the program of a seed is one of these: one of twelve.
pub fn is_for(seed: u64) -> bool {
    seed.is_multiple_of(12)
}

/// The ways to hold an object, by their names in the prelude.
fn holders() -> Vec<&'static str> {
    let table = PRELUDE.split_once("var holders = {\n").and_then(|(_, rest)| rest.split_once("\n};"));
    let (table, _) = table.expect("the prelude has them");
    table.lines().filter_map(|line| line.split_once(": ")).map(|(name, _)| name.trim()).collect()
}

struct Writer {
    random: Random,
    holders: Vec<&'static str>,
    objects: u64,
}

impl Writer {
    fn object(&mut self) -> String {
        format!("o[{}]", self.random.below(self.objects))
    }

    /// Something that holds one of the objects.
    fn holder(&mut self) -> String {
        let name = self.holders[usize::try_from(self.random.below(self.holders.len() as u64)).unwrap_or(0)];
        format!("holders.{name}({})", self.object())
    }

    /// Whether something happens that does so many times of ten.
    fn often(&mut self, times: u64) -> bool {
        self.random.below(10) < times
    }

    /// What the objects are to each other, one statement each.
    fn graph(&mut self) -> Vec<String> {
        let mut out = Vec::new();
        for i in 0..self.objects / 2 + self.random.below(3 * self.objects / 2) {
            let from = self.object();
            out.push(format!("{from}.e{i} = {};", self.holder()));
        }
        for i in 0..1 + self.random.below(3) {
            out.push(format!("const map{i} = new WeakMap(), set{i} = new WeakSet();"));
            // They are held from outside, or by one of the objects.
            out.push(match self.often(3) {
                true => format!("roots.push(map{i}, set{i});"),
                false => {
                    let owner = self.object();
                    format!("{owner}.map{i} = map{i}; {owner}.set{i} = set{i};")
                }
            });
            for _ in 0..1 + self.random.below(self.objects) {
                let key = self.object();
                let value = if self.often(7) { self.object() } else { self.holder() };
                out.push(format!("map{i}.set({key}, {value});"));
            }
            if self.often(5) {
                out.push(format!("set{i}.add({});", self.object()));
            }
        }
        for i in 0..self.random.below(4) {
            let from = self.object();
            out.push(format!("{from}.weak{i} = new WeakRef({});", self.object()));
        }
        for i in 0..self.objects {
            // A value that is an object is held by the registry, so it is a new one.
            match self.random.below(10) {
                0..6 => out.push(format!("registry.register(o[{i}], 'n{i}');")),
                6 => out
                    .push(format!("registry.register(o[{i}], {{ name: 'n{i}', held: {} }});", self.object())),
                7 => out.push(format!("registry.register(o[{i}], 'n{i}', {});", self.object())),
                _ => {}
            }
        }
        for _ in 0..1 + self.random.below(self.objects / 3 + 1) {
            out.push(format!("roots.push({});", self.object()));
        }
        if self.often(3) {
            out.push(format!("registry.unregister({});", self.object()));
        }
        out
    }
}

/// The program of a seed.
pub fn program(seed: u64) -> Node {
    let mut random = Random(seed);
    let objects = 3 + random.below(9);
    let mut writer = Writer { random, holders: holders(), objects };
    let statement = |text: String| Node::text(Kind::Statement, &text);
    let graph = writer.graph().into_iter().map(statement).collect();
    // A script that lets some of the roots go and collects, and one that looks.
    let look =
        "log(refs.map((ref) => (ref.deref() === undefined ? '-' : '+')).join(''), seen.sort().join());";
    let phase = |drop: String| {
        let parts = vec![
            Part::Text(format!("\n{LATER}\n")),
            Part::One(statement(drop)),
            Part::Text(format!("\n$262.gc();\n{LATER}\n{look}")),
        ];
        Node { kind: Kind::Other, parts }
    };
    let mut phases = vec![phase(";".to_string())];
    for _ in 0..1 + writer.random.below(3) {
        let (at, count) = (writer.random.below(4), 1 + writer.random.below(2));
        // The value of a statement is there until another one has a value, for some engines
        // (known: value-of-a-statement-before).
        phases.push(phase(format!("void roots.splice({at}, {count});")));
    }
    phases.push(phase("roots.length = 0;".to_string()));
    let parts = vec![
        Part::Text(format!(
            "var refs = [], roots = [], seen = [];\n\
             var registry = new FinalizationRegistry((held) => {{\n  \
               seen.push(typeof held === 'string' ? held : `object ${{held.name}}`);\n\
             }});\n\
             (function () {{\n  \
               const o = Array.from({{ length: {objects} }}, () => ({{}}));\n  "
        )),
        Part::Many { separator: "\n  ", items: graph },
        Part::Text("\n  refs = o.map((object) => new WeakRef(object));\n})();".to_string()),
        Part::Many { separator: "", items: phases },
    ];
    Node { kind: Kind::Other, parts }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 013 FR5, spec 004 FR6: every way to hold an object comes up, and there are the 41 that the prelude has.
    #[test]
    fn every_way_to_hold_an_object_comes_up() {
        let names = holders();
        assert_eq!(names.len(), 41, "{names:?}");
        let text: String = (0..200).map(|seed| program(seed).to_string()).collect();
        for name in names {
            assert!(text.contains(&format!("holders.{name}(")), "{name}");
        }
    }

    /// spec 004 FR6: a seed gives one program, and another one another. Each has scripts of its own for every time that it
    /// collects.
    #[test]
    fn programs_about_garbage_depend_on_the_seed_only() {
        assert_eq!(program(12), program(12));
        assert_ne!(program(12), program(24));
        for seed in 0..50 {
            let text = program(seed).to_string();
            assert_eq!(
                text.lines().filter(|line| *line == LATER).count(),
                2 * text.matches("$262.gc()").count()
            );
            assert!(text.matches("$262.gc()").count() >= 3);
        }
    }
}
