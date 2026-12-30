//! The examples of the text that are WGSL: what a test of the parser has to read.

use notation::whatwg::{Element, Node};

use crate::page::elements;

/// An example. The class of its block says what it is a part of, or that it has an error on purpose.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Example {
    /// The section that it is in, and its number among those there, from 1: `9.4.3/2`.
    pub place: String,
    /// Declarations of a module, or statements of a function. Some do not say which.
    pub scope: Option<&'static str>,
    pub has_error: bool,
    pub code: String,
}

/// The examples of a page.
pub fn examples(root: &Element) -> Vec<Example> {
    let mut out = Vec::new();
    walk(root, None, &mut String::new(), &mut 0, &mut out);
    out
}

fn walk(
    element: &Element,
    class: Option<&Element>,
    section: &mut String,
    number: &mut usize,
    out: &mut Vec<Example>,
) {
    for child in elements(element) {
        if child.has_class("heading") {
            (*section, *number) = (child.attribute("data-level").to_string(), 0);
        }
        let class = if child.has_class("example") { Some(child) } else { class };
        match class.filter(|class| child.name == "pre" && class.has_class("wgsl")) {
            Some(class) => {
                *number += 1;
                let scopes =
                    [("global-scope", "module"), ("function-scope", "function"), ("type-scope", "type")];
                let mut code = String::new();
                raw(child, &mut code);
                out.push(Example {
                    place: format!("{section}/{number}"),
                    scope: scopes.into_iter().find(|(name, _)| class.has_class(name)).map(|(_, scope)| scope),
                    has_error: class.has_class("expect-error"),
                    code: code.trim_matches('\n').to_string(),
                });
            }
            None => walk(child, class, section, number, out),
        }
    }
}

/// The characters of an element as they are.
fn raw(element: &Element, out: &mut String) {
    for node in &element.children {
        match node {
            Node::Text(text) => out.push_str(text),
            Node::Element(child) => raw(child, out),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR1: the examples of the text are found with what they say of themselves.
    #[test]
    fn examples_are_found() {
        let page = notation::whatwg::page(
            "<h2 class=heading data-level=1>1. A</h2><pre>x</pre><div class='example wgsl global-scope'><div><pre class=highlight>\n\
             <c->let</c-> a;\n  b</pre></div><pre>c</pre></div><h2 class=heading data-level=2>2. B</h2>\
             <div class='example wgsl expect-error'><pre>d</pre></div><div class=example><pre>e</pre></div>",
        );
        let found = examples(&page.unwrap());
        let shown: Vec<_> =
            found.iter().map(|e| (e.place.as_str(), e.scope, e.has_error, e.code.as_str())).collect();
        assert_eq!(
            shown,
            [
                ("1/1", Some("module"), false, "let a;\n  b"),
                ("1/2", Some("module"), false, "c"),
                ("2/1", None, true, "d")
            ]
        );
    }
}
