//! The Unicode Character Database in XML, as UAX #42 describes it: another edition of the same data, which Unicode makes itself.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};

/// The code points and their values, each from where it begins.
pub type Runs = Vec<(u32, String)>;

/// What of the XML is compared.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Ucd {
    /// Each attribute of the code points. It is empty where the file has none.
    pub attributes: BTreeMap<String, Runs>,
    /// `standardized-variant`: the sequence, what it is, and for which shapes it is.
    pub variants: Vec<(String, String, String)>,
}

/// A tag. The one that ends an element has no attributes.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tag<'a> {
    name: &'a str,
    attributes: Vec<(&'a str, &'a str)>,
}

/// The next tag of a text, and what follows it. Comments and the text between tags are passed over.
fn tag(text: &str) -> Result<Option<(Tag<'_>, &str)>> {
    let Some((_, rest)) = text.split_once('<') else { return Ok(None) };
    if let Some(rest) = rest.strip_prefix("!--") {
        return tag(rest.split_once("-->").context("a comment without an end")?.1);
    }
    if let Some(rest) = rest.strip_prefix('?') {
        return tag(rest.split_once("?>").context("an instruction without an end")?.1);
    }
    let end = |c: char| c.is_ascii_whitespace() || c == '>' || c == '/';
    // `</char>` is called `/char`.
    let at = rest[1..].find(end).context("a tag without an end")? + 1;
    let (name, mut rest) = rest.split_at(at);
    let mut attributes = Vec::new();
    loop {
        rest = rest.trim_start();
        if let Some(rest) = rest.strip_prefix('/').unwrap_or(rest).strip_prefix('>') {
            return Ok(Some((Tag { name, attributes }, rest)));
        }
        let (own, value) = rest.split_once("=\"").with_context(|| format!("<{name}> without an end"))?;
        let (value, after) = value.split_once('"').with_context(|| format!("no end of {own}"))?;
        attributes.push((own, value));
        rest = after;
    }
}

/// A value without the five entities of XML.
fn read(value: &str) -> Result<String> {
    let of = [("&lt;", "<"), ("&gt;", ">"), ("&quot;", "\""), ("&apos;", "'"), ("&amp;", "&")];
    let mut parts = value.split('&');
    let mut found = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let part = format!("&{part}");
        let entity = of.iter().find_map(|(name, is)| Some((*is, part.strip_prefix(name)?)));
        let (is, rest) = entity.with_context(|| format!("an unknown entity in `{value}`"))?;
        found.push_str(is);
        found.push_str(rest);
    }
    Ok(found)
}

/// A code point as the files write it.
pub fn hex(c: u32) -> String {
    format!("{c:04X}")
}

/// The elements for code points: "it is useful to split them into four types" (§4.2).
const CODE_POINTS: [&str; 4] = ["char", "reserved", "surrogate", "noncharacter"];

impl Ucd {
    pub fn read(text: &str) -> Result<Ucd> {
        let mut found = Ucd::default();
        // The attributes of the code points, the values of the group, and those of the last element, by one number for each.
        let mut names: Vec<&str> = Vec::new();
        let mut group: Vec<Option<&str>> = Vec::new();
        let mut columns: Vec<Runs> = Vec::new();
        let mut next = 0;
        let mut rest = text;
        while let Some((Tag { name, attributes }, after)) = tag(rest)? {
            rest = after;
            let mut own = group.clone();
            if name == "group" || CODE_POINTS.contains(&name) {
                for (attribute, value) in &attributes {
                    let place = names.iter().position(|known| known == attribute).unwrap_or_else(|| {
                        names.push(attribute);
                        columns.push(Vec::new());
                        names.len() - 1
                    });
                    own.resize(names.len(), None);
                    own[place] = Some(value);
                }
            }
            match name {
                // "If a code point inside a group does not list explicitly a property but the group lists it, then the code point
                // inherits that property from its group" (§4.3).
                "group" => group = own,
                "/group" => group.clear(),
                "standardized-variant" => {
                    let [cps, desc, when] = ["cps", "desc", "when"].map(|wanted| {
                        let value = attributes.iter().find(|(name, _)| *name == wanted);
                        value.map(|(_, value)| value.to_string()).with_context(|| format!("no {wanted}"))
                    });
                    found.variants.push((cps?, desc?, when?));
                }
                _ if CODE_POINTS.contains(&name) => {
                    let number = |wanted: &str| {
                        let value = attributes.iter().find(|(name, _)| *name == wanted);
                        value.map(|(_, value)| u32::from_str_radix(value, 16)).transpose()
                    };
                    let (first, last) = match (number("cp")?, number("first-cp")?, number("last-cp")?) {
                        (Some(c), None, None) => (c, c),
                        (None, Some(first), Some(last)) => (first, last),
                        _ => bail!("an element of no code points: {attributes:?}"),
                    };
                    ensure!(first == next && first <= last, "after U+{next:04X} comes U+{first:04X}");
                    next = last + 1;
                    let own_number = hex(first);
                    for (place, column) in columns.iter_mut().enumerate() {
                        let value = own.get(place).copied().flatten().unwrap_or_default();
                        // "if the value of a decomposition mapping is the character itself, we use the attribute value #" (§4.4.8). It
                        // may be written out too.
                        let value = if first == last && value == own_number { "#" } else { value };
                        if column.is_empty() && first > 0 {
                            column.push((0, String::new()));
                        }
                        let value = read(value)?;
                        if column.last().is_none_or(|(_, last)| *last != value) {
                            column.push((first, value));
                        }
                    }
                }
                _ => {}
            }
        }
        ensure!(next == 0x11_0000, "the last code point is U+{next:04X}");
        let of_place = ["cp", "first-cp", "last-cp"];
        let all = names.into_iter().zip(columns).filter(|(name, _)| !of_place.contains(name));
        found.attributes = all.map(|(name, column)| (name.to_string(), column)).collect();
        Ok(found)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SMALL: &str = r##"<?xml version="1.0"?>
<!-- <char cp="0000" gc="Lu"/> -->
<ucd xmlns="x"><description>Unicode</description><repertoire>
<group gc="Cc" dm="#">
  <char cp="0000"><name-alias alias="NULL" type="control"/></char>
  <char first-cp="0001" last-cp="0040" gc="Po"/><char cp="0041" gc="Lu" dm="0041"/>
</group>
<group gc="Cn" dm="#"><reserved first-cp="0042" last-cp="10FFFF"/></group>
</repertoire><standardized-variants>
<standardized-variant cps="0030 FE00" desc="short diagonal stroke form" when=""/></standardized-variants></ucd>"##;

    fn runs(all: &[(u32, &str)]) -> Runs {
        all.iter().map(|(c, value)| (*c, value.to_string())).collect()
    }

    /// spec 061 FR17: the values of a code point are its own and those of its group.
    #[test]
    fn code_points_have_what_their_group_has() {
        let read = Ucd::read(SMALL).unwrap();
        assert_eq!(read.attributes["gc"], runs(&[(0, "Cc"), (1, "Po"), (0x41, "Lu"), (0x42, "Cn")]));
        assert_eq!(read.attributes["dm"], runs(&[(0, "#")]));
        assert_eq!(read.attributes.len(), 2);
        let variant = ("0030 FE00", "short diagonal stroke form", "");
        assert_eq!(read.variants, [(variant.0.into(), variant.1.into(), variant.2.into())]);
        // An attribute that only some code points have.
        let some = SMALL.replace("cp=\"0041\"", "cp=\"0041\" EqUIdeo=\"4E00\"");
        let read = Ucd::read(&some).unwrap();
        assert_eq!(read.attributes["EqUIdeo"], runs(&[(0, ""), (0x41, "4E00"), (0x42, "")]));
    }

    #[test]
    fn entities_are_read() {
        assert_eq!(read("a &gt; b&amp;lt;&quot;").unwrap(), "a > b&lt;\"");
        assert!(read("a & b").is_err());
    }

    /// spec 061 FR17, spec 002 FR13: a file that leaves code points out or has them twice is refused.
    #[test]
    fn every_code_point_is_there_once() {
        for (from, to) in [
            ("last-cp=\"0040\"", "last-cp=\"003F\""),
            ("last-cp=\"0040\"", "last-cp=\"0041\""),
            ("last-cp=\"10FFFF\"", "last-cp=\"10FFFE\""),
            ("cp=\"0041\" gc", "gc"),
            ("gc=\"Po\"", "gc=\"&no;\""),
        ] {
            assert!(SMALL.contains(from), "{from}");
            assert!(Ucd::read(&SMALL.replace(from, to)).is_err(), "{to}");
        }
    }
}
