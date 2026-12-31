//! What the reader of the grammars needs of a page of UTS #35: its tables, its blocks and its paragraphs, each with its text and the anchor that it
//! stands under.

use anyhow::{Context as _, Result};
use notation::whatwg::{self, Element, Node};

/// Something on a page.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    /// The anchor of the last heading before it.
    pub under: String,
    pub what: What,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum What {
    /// A table, as rows of cells.
    Table(Vec<Vec<String>>),
    /// What stands in a `<pre>`.
    Block(String),
    /// What stands in a `<p>`, with a line for each `<br>`. The page has no other line ends.
    Paragraph(String),
}

/// What there is on a page, in its order.
pub fn pieces(page: &str) -> Result<Vec<Piece>> {
    let root = whatwg::page(page)?;
    let (mut under, mut found) = (String::new(), Vec::new());
    walk(&root, &mut under, &mut found)?;
    Ok(found)
}

fn walk(element: &Element, under: &mut String, found: &mut Vec<Piece>) -> Result<()> {
    let mut add = |under: &String, what| found.push(Piece { under: under.clone(), what });
    match element.name.as_str() {
        "h1" | "h2" | "h3" | "h4" | "h5" | "h6" => {
            if let Some(name) = anchor(element) {
                *under = name;
            }
        }
        "table" => {
            let mut rows = Vec::new();
            in_order(element, &mut |inside| match inside.name.as_str() {
                "tr" => rows.push(Some(Vec::new())),
                "th" | "td" => {
                    if let Some(Some(row)) = rows.last_mut() {
                        row.push(text(inside));
                    }
                }
                _ => {}
            });
            let rows = rows.into_iter().collect::<Option<Vec<_>>>().context("a table without rows")?;
            add(under, What::Table(rows));
            return Ok(());
        }
        "pre" => add(under, What::Block(text(element))),
        "p" => add(under, What::Paragraph(text(element))),
        _ => {}
    }
    for child in elements(element) {
        walk(child, under, found)?;
    }
    Ok(())
}

fn elements(of: &Element) -> impl Iterator<Item = &Element> {
    of.children.iter().filter_map(|child| match child {
        Node::Element(element) => Some(element),
        Node::Text(_) => None,
    })
}

fn in_order<'a>(element: &'a Element, see: &mut impl FnMut(&'a Element)) {
    for child in elements(element) {
        see(child);
        in_order(child, see);
    }
}

/// Where a link to a heading leads: the last anchor in it, or its own `id`.
fn anchor(heading: &Element) -> Option<String> {
    let mut found = None;
    in_order(heading, &mut |inside| {
        let name = inside.attribute("name");
        if inside.name == "a" && !name.is_empty() {
            found = Some(name.to_string());
        }
    });
    found.or_else(|| Some(heading.attribute("id").to_string()).filter(|id| !id.is_empty()))
}

/// The text of an element, with a line end for each `<br>`.
fn text(element: &Element) -> String {
    let mut found = String::new();
    for child in &element.children {
        match child {
            Node::Text(words) => found.push_str(words),
            Node::Element(inside) if inside.name == "br" => found.push('\n'),
            Node::Element(inside) => found.push_str(&text(inside)),
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR3: tables, blocks and paragraphs are found in their order, with what they stand under. What is in a table is only that.
    #[test]
    fn pieces_of_a_page_are_found() {
        let page = "<h2><a name=\"Hats\" href=\"#Hats\">Hats</a></h2><p>A hat<br>&nbsp;| a lid &lt;x&gt;</p>\
                    <h3 id=\"lids-of-hats\"><a name=\"Lids\">Lids</a></h3><table><thead><tr><th></th><th>EBNF</th></tr></thead><tbody><tr><td><a name=\"lid\">lid</a></td>\
                    <td><pre>= &quot;l&quot;<br>| lid</pre></td></tr></tbody></table><h4>No anchor</h4><pre><code>a = b\n  | c</code></pre>";
        let found = pieces(page).expect("it is read");
        let row = |cells: &[&str]| cells.iter().map(|cell| cell.to_string()).collect::<Vec<_>>();
        let of = |under: &str, what| Piece { under: under.to_string(), what };
        assert_eq!(
            found,
            [
                of("Hats", What::Paragraph("A hat\n | a lid <x>".to_string())),
                of("Lids", What::Table(vec![row(&["", "EBNF"]), row(&["lid", "= \"l\"\n| lid"])])),
                of("Lids", What::Block("a = b\n  | c".to_string())),
            ]
        );
    }
}
