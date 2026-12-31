//! Holds the list to the program: what its bindings have, with their kinds, values, attributes and names.

use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;

use crate::bindings::{Attributes, Id, Key, Member, Object};
use crate::list::{FOR_LIB_ONLY, List, What};

/// What `lib/` has changed in a binding before a program can look at it.
const CHANGED: &[(&str, &str)] = &[
    // `delete bufferBinding.setBufferPrototype` in `lib/internal/bootstrap/node.js`
    ("buffer.setBufferPrototype", "it is not there"),
    // `rawMethods.resetStdioForTesting = function() {` in `lib/internal/bootstrap/switches/is_main_thread.js`
    ("process_methods.resetStdioForTesting", "C++ does not define it"),
    // `ObjectFreeze(signals)` in `lib/os.js`
    ("constants.os.signals", "it takes no more members"),
    // Only in a program that has a script in itself: `IsSingleExecutable()`.
    ("sea.mainCodePath", "it is not there"),
];

/// `initializeDeprecations` in `lib/internal/process/pre_execution.js` gives `util` the functions of `types` for `process.binding`.
const TYPES_OF_UTIL: &str = "util.is";

struct Comparison<'l> {
    list: &'l List,
    found: Vec<String>,
}

/// What the program's bindings have and the list has not, or otherwise.
pub fn differences(list: &List, program: &Path) -> Result<Vec<String>> {
    let is_asked = |name: &&str| !FOR_LIB_ONLY.contains(name) && *name != "process";
    let names: Vec<&str> = list.bindings.bindings.iter().map(|b| b.name.as_str()).filter(is_asked).collect();
    let output = Command::new(program)
        .args(["--expose-internals", "--no-warnings", "--eval", include_str!("probe.js"), "--"])
        .args(&names)
        .output()
        .with_context(|| format!("running {}", program.display()))?;
    ensure!(output.status.success(), "the program says {}", String::from_utf8_lossy(&output.stderr));
    let all: Value = serde_json::from_slice(&output.stdout).context("what the probe prints")?;
    let mut comparison = Comparison { list, found: vec![] };
    for binding in list.bindings.bindings.iter().filter(|b| names.contains(&b.name.as_str())) {
        let there = &all[&binding.name];
        let object = &list.bindings.objects[binding.object];
        match there["members"].as_array() {
            Some(members) => comparison.object(&binding.name, object, members, there),
            None => comparison.differs(&binding.name, &there.to_string()),
        }
    }
    let is_changed = |line: &String| {
        (line.starts_with(TYPES_OF_UTIL) && line.ends_with("C++ does not define it"))
            || CHANGED.iter().any(|(name, what)| {
                line.strip_prefix(name).and_then(|l| l.strip_prefix(": ")).is_some_and(|l| l == *what)
            })
    };
    comparison.found.retain(|line| !is_changed(line));
    Ok(comparison.found)
}

/// Which functions of the classes refuse a `this` that is no object of their class, and whether the list says so.
pub fn receivers(list: &List, program: &Path) -> Result<Vec<String>> {
    let mut asked: Vec<(String, bool)> = Vec::new();
    for binding in list.bindings.bindings.iter().filter(|b| !FOR_LIB_ONLY.contains(&b.name.as_str())) {
        for member in &list.bindings.objects[binding.object].members {
            let What::Class(id) = list.what(member) else { continue };
            for method in &list.bindings.templates[id].prototype {
                let mut add = |kind: &str, f: Option<&crate::bindings::Callback>| {
                    if let Some(f) = f {
                        let names = [&binding.name, &member.key.show(), kind, &method.key.show()];
                        asked.push((names.join("|"), f.receiver.is_some()));
                    }
                };
                match list.what(method) {
                    What::Function(f, _) => add("value", Some(f)),
                    What::Accessor(get, set) => {
                        add("get", get);
                        add("set", set);
                    }
                    _ => {}
                }
            }
        }
    }
    let mut found = Vec::new();
    let mut rest = &asked[..];
    while let Some((next, _)) = rest.first() {
        let output = Command::new(program)
            .args(["--expose-internals", "--no-warnings", "--eval", include_str!("receivers.js"), "--"])
            .args(rest.iter().map(|(name, _)| name))
            .output()
            .with_context(|| format!("running {}", program.display()))?;
        let answers = String::from_utf8(output.stdout)?;
        let answers: Vec<&str> = answers.lines().collect();
        for ((name, is_refusing), answer) in rest.iter().zip(&answers) {
            let refuses = match *answer {
                "refuses" => true,
                "runs" => false,
                other => bail!("`{name}`: {other}"),
            };
            if refuses != *is_refusing {
                found.push(format!("{name}: it {answer}"));
            }
        }
        rest = &rest[answers.len()..];
        // One that ends the program runs.
        if let Some((name, is_refusing)) = rest.first() {
            ensure!(!output.status.success(), "no answer for `{name}`, asked from `{next}` on");
            if *is_refusing {
                found.push(format!("{name}: it runs"));
            }
            rest = &rest[1..];
        }
    }
    ensure!(!asked.is_empty(), "no class has a method");
    Ok(found)
}

fn attributes(a: Attributes) -> String {
    let of = |b: bool, c: &str| if b { "" } else { c }.to_string();
    of(a.read_only, "w") + &of(a.dont_enum, "e") + &of(a.dont_delete, "c")
}

impl Comparison<'_> {
    fn differs(&mut self, name: &str, how: &str) {
        self.found.push(format!("{name}: {how}"));
    }

    fn object(&mut self, name: &str, ours: &Object, theirs: &[Value], there: &Value) {
        if there["closed"] != ours.is_closed {
            self.differs(
                name,
                if ours.is_closed { "it takes more members" } else { "it takes no more members" },
            );
        }
        self.members(name, &ours.members, theirs);
    }

    fn members(&mut self, holder: &str, ours: &[Member], theirs: &[Value]) {
        let found = |key: &str| theirs.iter().find(|t| t["key"] == key);
        // A program sees the names that are symbols behind all others.
        let order: Vec<&str> = theirs.iter().filter_map(|t| t["key"].as_str()).collect();
        let place = |m: &Member| order.iter().position(|k| *k == m.key.show());
        let (texts, symbols): (Vec<&Member>, Vec<&Member>) =
            ours.iter().filter(|m| m.when.is_none()).partition(|m| matches!(m.key, Key::Text(_)));
        let places: Vec<usize> = texts.into_iter().chain(symbols).filter_map(place).collect();
        if !places.is_sorted() {
            self.differs(holder, &format!("its members stand in the order {}", order.join(", ")));
        }
        for member in ours {
            let name = format!("{holder}.{}", member.key.show());
            let Some(there) = found(&member.key.show()) else {
                self.differs(&name, "it is not there");
                continue;
            };
            let what = self.list.what(member);
            let expected = attributes(member.attributes);
            // An accessor has no `writable`.
            let is_accessor = there["t"] == "accessor";
            if there["a"] != (if is_accessor { expected.replace('w', "") } else { expected }) {
                self.differs(&name, &format!("its attributes are {}", there["a"]));
            }
            let own = if member.is_named { member.key.show() } else { String::new() };
            self.value(&name, Some(&own), &what, there);
        }
        for key in order.iter().filter(|k| !ours.iter().any(|m| m.key.show() == **k)) {
            self.differs(&format!("{holder}.{key}"), "C++ does not define it");
        }
    }

    fn value(&mut self, name: &str, key: Option<&str>, ours: &What, there: &Value) {
        let kind = there["t"].as_str().unwrap_or_default();
        let is_same = match ours {
            What::Number(n) if n.is_infinite() => there["v"] == "Infinity",
            What::Number(n) => kind == "number" && there["v"].as_f64() == Some(*n),
            What::BigInt(n) => kind == "bigint" && there["v"] == n.to_string(),
            What::Text(t) => kind == "string" && there["v"] == *t,
            What::Symbol(s) => kind == "symbol" && there["v"] == *s,
            What::Bool(b) => kind == "boolean" && there["v"] == *b,
            // The name is the one it was set by; a function without a prototype is no constructor.
            What::Function(_, length) => {
                let is_same = there["length"].as_f64() == Some(*length as f64)
                    && key.is_none_or(|k| there["name"] == *k);
                kind == "function" && there["prototype"].is_null() && is_same
            }
            What::Class(id) => return self.class(name, *id, there),
            What::Object(o) => {
                let object = &self.list.bindings.objects[*o];
                let Some(members) = there["members"].as_array() else {
                    return self.differs(name, &format!("it is {there}"));
                };
                if there["bare"] != object.bare {
                    self.differs(name, "its prototype is another one");
                }
                return self.object(name, object, members, there);
            }
            What::Items(items) => {
                let theirs = there["items"].as_array().cloned().unwrap_or_default();
                if kind != "array" || items.len() != theirs.len() {
                    return self
                        .differs(name, &format!("it has {} items, and here {}", theirs.len(), items.len()));
                }
                for (i, (ours, theirs)) in items.iter().zip(&theirs).enumerate() {
                    self.value(&format!("{name}[{i}]"), None, &self.list.value(ours), theirs);
                }
                return;
            }
            What::Accessor(get, set) => {
                kind == "accessor"
                    && there["get"].is_null() == get.is_none()
                    && there["set"].is_null() == set.is_none()
            }
            // A program sees its value like one that is there.
            What::Native(..) => ["string", "number", "object", "array", "other"].contains(&kind),
            What::Made => true,
        };
        if !is_same {
            self.differs(name, &format!("it is {there}"));
        }
    }

    fn class(&mut self, name: &str, id: Id, there: &Value) {
        let class = &self.list.bindings.templates[id];
        let (Some(prototype), Some(own)) = (there["prototype"].as_array(), there["own"].as_array()) else {
            return self.differs(name, "it is no class");
        };
        if there["name"] != class.name.as_deref().unwrap_or_default() {
            self.differs(name, &format!("its name is {}", there["name"]));
        }
        if there["length"].as_f64() != Some(class.length as f64) {
            self.differs(name, &format!("its length is {}", there["length"]));
        }
        if there["of"] != true {
            self.differs(name, "its own prototype is another one");
        }
        if there["kept"] != (if class.read_only_prototype { "" } else { "w" }) {
            self.differs(name, &format!("the attributes of its prototype are {}", there["kept"]));
        }
        let parent = class.parent.map(|p| self.list.bindings.templates[p].name.clone().unwrap_or_default());
        if there["parent"].as_str() != parent.as_deref() {
            self.differs(name, &format!("it is made from {}", there["parent"]));
        }
        self.members(&format!("{name}.prototype"), &class.prototype, prototype);
        self.members(name, &class.statics, own);
    }
}
