//! What ReSpec makes of its shorthand. Some texts of the W3C are pinned as their authors write them, and a browser runs ReSpec over the
//! page before anyone reads it: `|record|` is a name, `[=list/append=]` and `<a>NDEF message</a>` are links to definitions, `{{Node/data}}`
//! is code with a link, and `[[\Suspended]]` a slot. Here the page is changed in the same way, so that the reader of the web's texts
//! (`whatwg.rs`) finds what it finds in the others. The definitions are those of all the texts that are pinned.

use std::collections::HashMap;

use crate::whatwg::{Element, Node};

/// The definitions of all texts: for each term in small letters, what it is for, whether other texts are meant to use it, and where it is.
#[derive(Default)]
pub struct Terms {
    by_term: HashMap<String, Vec<Term>>,
}

struct Term {
    of: Vec<String>,
    text: String,
    target: String,
    is_element: bool,
}

/// Whether a page is a source that ReSpec has not run over.
pub fn is_source(page: &str) -> bool {
    page.contains("respecConfig") && page.contains("[=") && !page.contains("id=\"initialUserConfig\"")
}

/// Words in the form in which terms are compared.
fn plain(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ").replace(['‘', '’'], "'").to_lowercase()
}

/// The words of an element.
fn words_of(element: &Element) -> String {
    let one = |node: &Node| match node {
        Node::Text(text) => text.words.clone(),
        Node::Element(child) => words_of(child),
    };
    element.children.iter().map(one).collect()
}

fn set(element: &mut Element, name: &str, value: &str) {
    match element.attributes.iter_mut().find(|(known, _)| known == name) {
        Some((_, old)) => *old = value.to_string(),
        None => element.attributes.push((name.to_string(), value.to_string())),
    }
}

/// The terms that a definition has: `data-lt`, or its words.
fn terms(dfn: &Element) -> Vec<String> {
    let own = plain(&words_of(dfn));
    let more = [dfn.attribute("data-lt"), dfn.attribute("data-local-lt")]
        .into_iter()
        .flat_map(|list| list.split('|'))
        .map(plain)
        .filter(|term| !term.is_empty());
    let mut out: Vec<String> = more.collect();
    out.insert(0, own.trim_end_matches("()").to_string());
    out
}

/// Give each definition of a source an id, and the name of what it is for, which can be on an element around it.
pub fn name_definitions(tree: &mut Element) {
    fn go(element: &mut Element, around: &str) {
        let of = if element.attribute("data-dfn-for").is_empty() {
            around.to_string()
        } else {
            element.attribute("data-dfn-for").to_string()
        };
        if element.name == "dfn" {
            if element.attribute("id").is_empty() {
                let term = terms(element).remove(0);
                let slug: String = term.chars().map(|c| if c.is_alphanumeric() { c } else { '-' }).collect();
                let slug = slug.split('-').filter(|part| !part.is_empty()).collect::<Vec<_>>().join("-");
                let of_slug = plain(&of).replace(' ', "-");
                let id =
                    if of_slug.is_empty() { format!("dfn-{slug}") } else { format!("dfn-{of_slug}-{slug}") };
                set(element, "id", &id);
            }
            if !of.is_empty() {
                set(element, "data-dfn-for", &of);
                // `<section data-dfn-for="NDEFRecord">`: what an interface or a dictionary has.
                let is_interface = of.starts_with(|c: char| c.is_ascii_uppercase()) && !of.contains(' ');
                let is_name = !words_of(element).trim().contains(' ');
                if is_interface && is_name && element.attribute("data-dfn-type").is_empty() {
                    let kind = if words_of(element).trim().ends_with(')') { "method" } else { "attribute" };
                    set(element, "data-dfn-type", kind);
                }
            }
        }
        for node in &mut element.children {
            if let Node::Element(child) = node {
                go(child, &of);
            }
        }
    }
    go(tree, "");
}

impl Terms {
    /// Add the definitions of a text.
    pub fn add(&mut self, name: &str, tree: &Element) {
        self.add_under("", name, tree);
    }

    /// Those of an element under a heading with this id: “The ⟦`u`⟧ element” (HTML §4.5.22) has its id on the heading and none on the definition.
    fn add_under(&mut self, heading: &str, name: &str, tree: &Element) {
        if tree.name == "dfn" {
            let is_element = tree.attribute("data-dfn-type") == "element";
            let id = std::iter::once(tree).chain(tree.children.iter().filter_map(|node| match node {
                Node::Element(child) => Some(child),
                Node::Text(_) => None,
            }));
            let id = id.map(|element| element.attribute("id")).find(|id| !id.is_empty());
            let id = id.or_else(|| (is_element && !heading.is_empty()).then_some(heading));
            let cited = cited(tree);
            if let Some(target) = cited.or_else(|| id.map(|id| format!("{name}#{id}")))
                && tree.attribute("data-noexport").is_empty()
            {
                let of: Vec<String> = tree
                    .attribute("data-dfn-for")
                    .split(',')
                    .map(plain)
                    .filter(|of| !of.is_empty())
                    .collect();
                for term in terms(tree) {
                    self.by_term.entry(term).or_default().push(Term {
                        of: of.clone(),
                        text: name.to_string(),
                        target: target.clone(),
                        is_element,
                    });
                }
            }
            return;
        }
        let is_heading = matches!(tree.name.as_str(), "h2" | "h3" | "h4" | "h5" | "h6");
        let heading = if is_heading { tree.attribute("id") } else { heading };
        for node in &tree.children {
            if let Node::Element(child) = node {
                self.add_under(heading, name, child);
            }
        }
    }

    /// Where an element is defined: in the text itself, or in the first of the others that does.
    fn element(&self, name: &str, element: &str) -> Option<String> {
        let all = self.by_term.get(&plain(element))?;
        let own = all.iter().find(|one| one.is_element && one.text == name);
        let found = own.or_else(|| all.iter().find(|one| one.is_element))?;
        let here = found.target.strip_prefix(name).filter(|rest| rest.starts_with('#'));
        Some(here.unwrap_or(&found.target).to_string())
    }

    /// Where a term is defined: in the text itself, or in the first of the others that says it for the same thing.
    fn find(&self, name: &str, of: Option<&str>, term: &str) -> Option<String> {
        let term = plain(term);
        let term = term.trim_end_matches("()");
        let singular = [
            term.strip_suffix("ies").map(|t| format!("{t}y")),
            term.strip_suffix("es").map(str::to_string),
            term.strip_suffix('s').map(str::to_string),
        ];
        let ways = std::iter::once(term.to_string()).chain(singular.into_iter().flatten());
        let of = of.map(plain);
        for way in ways {
            let Some(all) = self.by_term.get(&way) else { continue };
            let fits = |one: &&Term| match &of {
                Some(of) => one.of.contains(of),
                None => one.of.is_empty(),
            };
            let own = all.iter().filter(fits).find(|one| one.text == name);
            let found = own
                .or_else(|| all.iter().find(fits))
                .or_else(|| all.iter().find(|one| of.is_none() && one.text == name));
            if let Some(found) = found {
                let here = found.target.strip_prefix(name).filter(|rest| rest.starts_with('#'));
                return Some(here.unwrap_or(&found.target).to_string());
            }
        }
        None
    }
}

/// Where `data-cite` leads: `!HTML#attr-lang` is `html#attr-lang`, and `html/document-sequences.html#active-document` is there too.
fn cited(element: &Element) -> Option<String> {
    let (text, id) = element.attribute("data-cite").trim_start_matches(['!', '?']).split_once('#')?;
    let text = text.split('/').next().unwrap_or(text).to_lowercase();
    let text = if text == "ui-events" { "uievents".to_string() } else { text };
    Some(format!("{text}#{id}"))
}

/// Do what ReSpec does in the page of a text.
pub fn expand(tree: &mut Element, name: &str, terms: &Terms) {
    if matches!(tree.name.as_str(), "pre" | "script" | "style") {
        return;
    }
    if tree.name == "a" && tree.attribute("href").is_empty() {
        let of = [tree.attribute("data-link-for"), tree.attribute("data-dfn-for")]
            .into_iter()
            .find(|of| !of.is_empty())
            .map(str::to_string);
        let term = if tree.attribute("data-lt").is_empty() {
            words_of(tree)
        } else {
            tree.attribute("data-lt").to_string()
        };
        if let Some(target) = cited(tree).or_else(|| terms.find(name, of.as_deref(), &term)) {
            set(tree, "href", &target);
        }
    }
    // A definition that only names another text's is a link to that one.
    if tree.name == "dfn"
        && let Some(target) = cited(tree)
    {
        tree.name = "a".to_string();
        set(tree, "href", &target);
    }
    let children = std::mem::take(&mut tree.children);
    for node in children {
        match node {
            Node::Text(text) if tree.name != "code" => shorthand(&text, name, terms, &mut tree.children),
            Node::Text(text) => tree.children.push(Node::Text(text.replace("[[\\", "[[").into())),
            Node::Element(mut child) => {
                expand(&mut child, name, terms);
                tree.children.push(Node::Element(child));
            }
        }
    }
}

fn element(name: &str, attributes: &[(&str, &str)], children: Vec<Node>) -> Node {
    let attributes = attributes.iter().map(|(name, value)| (name.to_string(), value.to_string())).collect();
    Node::Element(Element { name: name.to_string(), attributes, children })
}

/// The marks of the shorthand: what opens one, and what closes it.
const MARKS: &[(&str, &str)] =
    &[("[[[", "]]]"), ("[[", "]]"), ("[=", "=]"), ("[^", "^]"), ("{{", "}}"), ("|", "|"), ("`", "`")];

/// A text with the shorthand in it.
fn shorthand(text: &str, name: &str, terms: &Terms, out: &mut Vec<Node>) {
    let mut rest = text;
    let mut before = String::new();
    while !rest.is_empty() {
        let mark = MARKS.iter().find(|(open, _)| rest.starts_with(open));
        let inside = mark.and_then(|(open, close)| {
            let end = rest[open.len()..].find(close)?;
            Some((*open, &rest[open.len()..open.len() + end], open.len() + end + close.len()))
        });
        let made = inside.and_then(|(open, inside, len)| Some((made_of(open, inside, name, terms)?, len)));
        match made {
            Some((nodes, len)) => {
                if !before.is_empty() {
                    out.push(Node::Text(std::mem::take(&mut before).into()));
                }
                out.extend(nodes);
                rest = &rest[len..];
            }
            None => {
                let c = rest.chars().next().expect("it is not empty");
                before.push(c);
                rest = &rest[c.len_utf8()..];
            }
        }
    }
    if !before.is_empty() {
        out.push(Node::Text(before.into()));
    }
}

/// What one mark becomes, or nothing where it is none.
fn made_of(open: &str, inside: &str, name: &str, terms: &Terms) -> Option<Vec<Node>> {
    let text = |text: &str| Node::Text(text.to_string().into());
    let link = |of: Option<&str>, term: &str, shown: Vec<Node>| match terms.find(name, of, term) {
        Some(target) => vec![element("a", &[("href", &target)], shown)],
        None => shown,
    };
    let is_name =
        |text: &str| !text.is_empty() && text.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '-');
    match open {
        // `[[[#writing-content]]]` is the title of a section, and `[[[NFC-RTD]]]` that of a reference.
        "[[[" => Some(vec![text(inside.trim_start_matches(['#', '!', '?']))]),
        "[[" => match inside.strip_prefix('\\') {
            Some(slot) => Some(vec![text(&format!("[[{slot}]]"))]),
            // `[[!HTML]]`: a reference, which is no slot. One that starts with a small letter and has no other mark is.
            None if inside.starts_with(['!', '?'])
                || inside.chars().any(|c| c == '-' || c.is_ascii_uppercase())
                    && inside == inside.to_uppercase() =>
            {
                Some(vec![])
            }
            None => None,
        },
        "[=" => {
            let (term, shown) = inside.split_once('|').unwrap_or((inside, ""));
            let (of, term) = match term.split_once('/') {
                Some((of, term)) => (Some(of), term),
                None => (None, term),
            };
            let shown = if shown.is_empty() { term.trim() } else { shown.trim() };
            Some(link(of, term, vec![text(shown)]))
        }
        // `[^u^]` is an element, and `[^meta/http-equiv^]` one of its attributes.
        "[^" if !inside.contains('/') => {
            let shown = vec![text(inside)];
            let shown = match terms.element(name, inside) {
                Some(target) => vec![element("a", &[("href", &target)], shown)],
                None => link(None, inside, shown),
            };
            Some(vec![element("code", &[], shown)])
        }
        "[^" => {
            let last = inside.rsplit('/').next().unwrap_or(inside);
            Some(vec![element(
                "code",
                &[],
                link(
                    inside.contains('/').then(|| inside.split('/').next()).flatten(),
                    last,
                    vec![text(last)],
                ),
            )])
        }
        "{{" => {
            let inside = inside.split('|').next().unwrap_or(inside).trim();
            // `{{"AbortError"}}`, `{{PermissionState["granted"]}}` and `{{PermissionState/"granted"}}` are strings.
            if let Some((of, value)) = inside.split_once('"')
                && let Some(value) = value.split('"').next()
            {
                let of = of.trim_end_matches(['[', '/', ' ']);
                let shown = vec![text(value)];
                let linked = link((!of.is_empty()).then_some(of), value, shown);
                return Some([vec![text("\"")], linked, vec![text("\"")]].concat());
            }
            let (of, member) = match inside.split_once('/') {
                Some((of, member)) => (Some(of.trim()), member.trim()),
                None => (None, inside),
            };
            // A slot is no code.
            if member.starts_with("[[") {
                return Some(link(of, member, vec![text(member)]));
            }
            let term = member.split('(').next().unwrap_or(member);
            Some(vec![element("code", &[], link(of, term, vec![text(member)]))])
        }
        "|" => {
            let (alias, _) = inside.split_once(':').unwrap_or((inside, ""));
            let fits =
                alias.starts_with(|c: char| c.is_alphabetic()) && alias.split_whitespace().all(is_name);
            fits.then(|| {
                vec![element("var", &[], vec![text(&alias.split_whitespace().collect::<Vec<_>>().join(" "))])]
            })
        }
        _ => (!inside.is_empty() && !inside.contains('\n'))
            .then(|| vec![element("code", &[], vec![text(inside)])]),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::whatwg;

    /// spec 020 FR1: the shorthand of a ReSpec source becomes names, links and code, as in the page that a reader sees.
    #[test]
    fn shorthand_becomes_marks_and_links() {
        let mut page = whatwg::page(
            "<section data-dfn-for=R><p>A <dfn>NDEF message</dfn> has <dfn data-dfn-for=''>data</dfn>.<p>To <dfn>read it</dfn>:<ol><li>\
             Let |r:Record| be [=list/append|appended=] to |r|'s [[\\Kept]] and an <a>NDEF messages</a> [[!RFC1]].\
             <li>[=Read it=] with a {{\"AbortError\"}} {{DOMException}}, `1`, {{S[\"on\"]}}, or a | b |.</ol></section>",
        )
        .expect("a page");
        let other = whatwg::page("<dfn id=list-append data-dfn-for=list>append</dfn>").expect("a page");
        name_definitions(&mut page);
        let mut terms = Terms::default();
        terms.add("infra", &other);
        terms.add("x", &page);
        expand(&mut page, "x", &terms);
        let page = whatwg::Standard::of(page);
        let steps: Vec<_> = page.lists()[0].algorithm.steps.iter().map(|step| step.text.clone()).collect();
        assert_eq!(
            &*steps[0],
            "Let _r_ be appended to _r_'s [[Kept]] and an NDEF messages .".replace(" .", ".")
        );
        let targets: Vec<&str> = steps[0].links().iter().map(|link| link.target.as_str()).collect();
        assert_eq!(targets, ["infra#list-append", "#dfn-r-ndef-message"]);
        assert_eq!(&*steps[1], "Read it with a *\"AbortError\"* `DOMException`, `1`, *\"on\"*, or a | b |.");
    }

    /// spec 020 FR1: `[^u^]` is the element, which HTML defines under a heading that has the id, and not another thing with its name.
    #[test]
    fn an_element_is_found_by_its_name() {
        let html = whatwg::page(
            "<p>The <dfn id=dom-font data-dfn-for=T data-dfn-type=attribute><code>font</code></dfn>.<h4 id=the-u-element>4.5.22 The \
             <dfn data-dfn-type=element><code>u</code></dfn> element</h4><p><dfn id=u>u</dfn> and <dfn id=font data-dfn-type=element>font</dfn>.",
        );
        let mut page = whatwg::page(
            "<p>To <dfn id=do>do it</dfn>:<ol><li>If |x| is a [^u^] element, return null.<li>If |x| is a [^font^], return null.</ol>",
        )
        .expect("a page");
        let mut terms = Terms::default();
        terms.add("html", &html.expect("a page"));
        expand(&mut page, "x", &terms);
        let page = whatwg::Standard::of(page);
        let steps = &page.lists()[0].algorithm.steps;
        let targets: Vec<&str> =
            steps.iter().flat_map(|step| step.text.links()).map(|link| link.target.as_str()).collect();
        assert_eq!(targets, ["html#the-u-element", "html#font"]);
    }
}
