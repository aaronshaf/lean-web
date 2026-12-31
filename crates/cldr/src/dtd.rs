//! What a document type of Unicode's locale data says of its attributes, with the remarks that UTS #35 describes (Part 1,
//! `#DTD_Annotations`): an attribute tells its element from others of the same name, or it is a value beside the element's own, or a remark.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// It distinguishes the element.
    Key,
    /// `@VALUE`
    Value,
    /// `@METADATA`
    Remark,
}

#[derive(Debug)]
struct Attribute {
    kind: Kind,
    /// The value that it has where a file gives none.
    default: Option<String>,
    /// Whether white space in it means something (`CDATA`). In the other types it stands between names, and one is as good as many (XML §3.3.3).
    is_text: bool,
}

#[derive(Debug, Default)]
pub struct DocumentType {
    /// The attributes by the element and the name.
    attributes: BTreeMap<(String, String), Attribute>,
    /// The elements whose order means something, and which nothing inherits.
    pub ordered: BTreeSet<String>,
}

impl DocumentType {
    pub fn read(source: &str) -> Result<DocumentType> {
        let mut found = DocumentType::default();
        // What the next remarks are about.
        let mut last: Option<(String, Option<String>)> = None;
        let mut rest = source;
        while let Some(at) = rest.find("<!") {
            rest = &rest[at..];
            if let Some(remark) = rest.strip_prefix("<!--") {
                let (remark, after) = remark.split_once("-->").context("a remark without an end")?;
                rest = after;
                let Some(remark) = remark.strip_prefix('@') else { continue };
                let (element, attribute) = last.as_ref().context("a remark about nothing")?;
                match attribute {
                    Some(attribute) => {
                        let kind = match remark.split(':').next() {
                            Some("VALUE") => Kind::Value,
                            Some("METADATA") => Kind::Remark,
                            _ => continue,
                        };
                        let own = (element.clone(), attribute.clone());
                        found.attributes.get_mut(&own).context("an attribute that is not declared")?.kind =
                            kind;
                    }
                    None if remark == "ORDERED" => drop(found.ordered.insert(element.clone())),
                    None => (),
                }
                continue;
            }
            let (declaration, after) = rest.split_once('>').context("a declaration without an end")?;
            rest = after;
            let mut words = declaration.split_whitespace();
            match words.next() {
                Some("<!ELEMENT") => {
                    last = Some((words.next().context("an element without a name")?.to_string(), None));
                }
                Some("<!ATTLIST") => {
                    let element = words.next().context("an attribute without an element")?.to_string();
                    let attribute = words.next().context("an attribute without a name")?.to_string();
                    let is_text = words.next() == Some("CDATA");
                    let default = declaration.split_once('"').map(|(_, value)| value.trim_end());
                    let default = default.and_then(|value| value.strip_suffix('"')).map(str::to_string);
                    let own = (element.clone(), attribute.clone());
                    ensure!(!found.attributes.contains_key(&own), "{element} has `{attribute}` twice");
                    found.attributes.insert(own, Attribute { kind: Kind::Key, default, is_text });
                    last = Some((element, Some(attribute)));
                }
                Some("<!ENTITY") => (),
                _ => bail!("`{declaration}` is no declaration"),
            }
        }
        Ok(found)
    }

    fn attribute(&self, element: &str, name: &str) -> Option<&Attribute> {
        // `xml:space` and the like belong to XML and not to the document type.
        self.attributes.get(&(element.to_string(), name.to_string()))
    }

    pub fn kind(&self, element: &str, attribute: &str) -> Option<Kind> {
        self.attribute(element, attribute).map(|attribute| attribute.kind)
    }

    /// The value of an attribute as its type has it.
    pub fn value(&self, element: &str, attribute: &str, value: &str) -> String {
        match self.attribute(element, attribute) {
            Some(attribute) if !attribute.is_text => value.split_whitespace().collect::<Vec<_>>().join(" "),
            _ => value.to_string(),
        }
    }

    /// The attributes of an element that have a value even where a file gives none.
    pub fn defaults(&self, element: &str) -> impl Iterator<Item = (&str, Kind, &str)> {
        let from = (element.to_string(), String::new());
        let own = self.attributes.range(from..).take_while(move |((of, _), _)| of == element);
        own.filter_map(|((_, name), attribute)| {
            Some((name.as_str(), attribute.kind, attribute.default.as_deref()?))
        })
    }
}
