//! A program as a tree of the things it is made of. One that shows a difference is made smaller by taking
//! things out of it, or putting something smaller of the same kind in their place.

/// What can take the place of what.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Statement,
    Expression,
    /// Something that only fits where it is.
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub kind: Kind,
    pub parts: Vec<Part>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    Text(String),
    One(Node),
    /// Some of them, any of which can be missing.
    Many {
        separator: &'static str,
        items: Vec<Node>,
    },
    /// A program inside of a string.
    Code(Node),
}

impl Node {
    pub fn text(kind: Kind, text: &str) -> Node {
        Node { kind, parts: vec![Part::Text(text.to_string())] }
    }

    fn write(&self, out: &mut String) {
        for part in &self.parts {
            match part {
                Part::Text(text) => out.push_str(text),
                Part::One(node) => node.write(out),
                Part::Many { separator, items } => {
                    for (i, item) in items.iter().enumerate() {
                        out.push_str(if i == 0 { "" } else { separator });
                        item.write(out);
                    }
                }
                Part::Code(node) => out.push_str(&quote(&node.to_string())),
            }
        }
    }

    /// How much there is to it.
    pub fn size(&self) -> usize {
        1 + self.children().map(Node::size).sum::<usize>()
    }

    fn children(&self) -> impl Iterator<Item = &Node> {
        self.parts.iter().flat_map(|part| match part {
            Part::Text(_) => &[][..],
            Part::One(node) | Part::Code(node) => std::slice::from_ref(node),
            Part::Many { items, .. } => items,
        })
    }

    /// Every way to make it smaller by one step, the largest steps first.
    pub fn smaller(&self) -> Vec<Node> {
        let mut found = Vec::new();
        self.steps(&mut |node| found.push(node));
        found.sort_by_key(Node::size);
        found
    }

    /// Give `take` this node with one thing changed in it, for everything that can be.
    fn steps(&self, take: &mut dyn FnMut(Node)) {
        // Something of its kind that is inside of it, or the least there is of the kind.
        let least = match self.kind {
            Kind::Statement => Some(";"),
            Kind::Expression => Some("0"),
            Kind::Other => None,
        };
        if let Some(least) = least {
            let least = Node::text(self.kind, least);
            if self.size() > 1 || self.to_string().len() > 6 {
                take(least);
            }
            self.inner(self.kind, &mut |node| take(node.clone()));
        }
        for (i, part) in self.parts.iter().enumerate() {
            let mut with = |part: Part| {
                let mut node = self.clone();
                node.parts[i] = part;
                take(node);
            };
            match part {
                Part::Text(_) => {}
                Part::One(node) => node.steps(&mut |node| with(Part::One(node))),
                Part::Code(node) => node.steps(&mut |node| with(Part::Code(node))),
                Part::Many { separator, items } => {
                    if items.len() > 2 {
                        let (first, second) = items.split_at(items.len() / 2);
                        with(Part::Many { separator, items: first.to_vec() });
                        with(Part::Many { separator, items: second.to_vec() });
                    }
                    for j in 0..items.len() {
                        let mut fewer = items.clone();
                        fewer.remove(j);
                        with(Part::Many { separator, items: fewer });
                    }
                    for (j, item) in items.iter().enumerate() {
                        item.steps(&mut |node| {
                            let mut items = items.clone();
                            items[j] = node;
                            with(Part::Many { separator, items });
                        });
                    }
                }
            }
        }
    }

    /// The nearest nodes of a kind that are inside of this one.
    fn inner<'a>(&'a self, kind: Kind, take: &mut dyn FnMut(&'a Node)) {
        for child in self.children() {
            if child.kind == kind { take(child) } else { child.inner(kind, take) }
        }
    }
}

impl std::fmt::Display for Node {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut out = String::new();
        self.write(&mut out);
        f.write_str(&out)
    }
}

/// A string literal of JavaScript.
pub fn quote(text: &str) -> String {
    let escaped = text.replace('\\', "\\\\").replace('\'', "\\'").replace('\n', "\\n");
    format!("'{escaped}'")
}

/// Make it as small as it gets while `is_wanted` holds, in at most `tries` tries.
pub fn reduce(mut node: Node, mut tries: usize, mut is_wanted: impl FnMut(&Node) -> bool) -> Node {
    loop {
        let size = node.size();
        let smaller = node.smaller().into_iter().filter(|other| other.size() <= size && *other != node);
        let found = smaller.take(tries).enumerate().find(|(_, other)| is_wanted(other));
        let Some((tried, found)) = found else { return node };
        tries = tries.saturating_sub(tried + 1);
        node = found;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn statement(parts: Vec<Part>) -> Node {
        Node { kind: Kind::Statement, parts }
    }

    fn expression(text: &str) -> Node {
        Node::text(Kind::Expression, text)
    }

    /// spec 004 FR6: a program is made small: whatever does not matter to the difference goes, inside of a
    /// string as well, and what does stays.
    #[test]
    fn differences_are_made_small() {
        let call = |name: &str, inner: Node| Node {
            kind: Kind::Expression,
            parts: vec![Part::Text(format!("{name}(")), Part::One(inner), Part::Text(")".into())],
        };
        let expression_statement = |node: Node| statement(vec![Part::One(node), Part::Text(";".into())]);
        let inner = statement(vec![Part::Many {
            separator: " ",
            items: vec![
                expression_statement(call("one", expression("'some text'"))),
                expression_statement(call("two", call("bad", call("three", expression("'more text'"))))),
                expression_statement(expression("name")),
            ],
        }]);
        let program = statement(vec![
            Part::Text("eval(".into()),
            Part::Code(inner),
            Part::Text("); ".into()),
            Part::Many { separator: " ", items: vec![expression_statement(expression("x")); 5] },
        ]);
        assert!(
            program.to_string().starts_with(r"eval('one(\'some text\'); two(bad(three(\'more text\')));")
        );
        let small = reduce(program, 1000, |node| node.to_string().contains("bad("));
        assert_eq!(small.to_string(), "bad(0);");
        let few = reduce(small.clone(), 0, |_| true);
        assert_eq!(few, small);
    }

    #[test]
    fn text_is_quoted() {
        assert_eq!(quote("a('\\u0061');\n"), r"'a(\'\\u0061\');\n'");
    }
}
