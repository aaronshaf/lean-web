//! What Microsoft's headers declare, as `windows-rs` has it (`metadata/win32/wingdi.rdl`): structures with the types of their members, other names of types, and numbers.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};

/// A structure of C.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Structure {
    /// How its members are aligned, where the header says so: `#[packed(2)]`.
    pub packed: Option<u64>,
    /// Each with its type.
    pub members: Vec<(String, String)>,
}

/// The declarations of a header.
#[derive(Default)]
pub struct Header {
    structures: BTreeMap<String, Structure>,
    types: BTreeMap<String, String>,
    numbers: BTreeMap<String, i64>,
}

impl Header {
    pub fn read(text: &str) -> Result<Header> {
        let mut header = Header::default();
        let mut open: Option<(String, Structure)> = None;
        let mut packed = None;
        // How deep a line is inside of a member that has a type without a name.
        let mut depth = 0;
        for line in text.lines().map(str::trim) {
            if let Some((_, own)) = &mut open {
                if depth > 0 {
                    depth += usize::from(line.ends_with('{'));
                    depth -= usize::from(line.starts_with('}'));
                } else if let Some((name, of)) = line.split_once(": ").filter(|_| line.ends_with('{')) {
                    // `union`, which no structure here has.
                    own.members.push((name.to_string(), of.to_string()));
                    depth = 1;
                } else if line == "}" {
                    let (name, own) = open.take().context("one is open")?;
                    ensure!(header.structures.insert(name.clone(), own).is_none(), "`{name}` is there twice");
                } else {
                    let (name, of) = line
                        .strip_suffix(',')
                        .and_then(|own| own.split_once(": "))
                        .with_context(|| format!("`{line}` is no member"))?;
                    own.members.push((name.to_string(), of.to_string()));
                }
            } else if let Some(count) = line.strip_prefix("#[packed(").and_then(|own| own.strip_suffix(")]"))
            {
                packed = Some(count.parse()?);
                continue;
            } else if let Some(name) = line.strip_prefix("struct ").and_then(|own| own.strip_suffix(" {")) {
                open = Some((name.to_string(), Structure { packed, members: Vec::new() }));
            } else if let Some((name, of)) = line
                .strip_prefix("type ")
                .and_then(|own| own.strip_suffix(';'))
                .and_then(|own| own.split_once(" = "))
            {
                header.types.insert(name.to_string(), of.to_string());
            } else if let Some((name, value)) = line
                .strip_prefix("const ")
                .and_then(|own| own.strip_suffix(';'))
                .and_then(|own| own.split_once(": "))
                && let Some(value) = value.split_once(" = ").and_then(|(_, value)| value.parse().ok())
            {
                header.numbers.insert(name.to_string(), value);
            }
            packed = None;
        }
        ensure!(open.is_none(), "a structure has no end");
        Ok(header)
    }

    pub fn structure(&self, name: &str) -> Result<&Structure> {
        self.structures.get(name).with_context(|| format!("the header has no structure `{name}`"))
    }

    pub fn number(&self, name: &str) -> Result<i64> {
        self.numbers.get(name).copied().with_context(|| format!("the header has no number `{name}`"))
    }

    /// A type that is no other name of one.
    fn itself<'a>(&'a self, of: &'a str) -> &'a str {
        self.types.get(of).map_or(of, |own| self.itself(own))
    }

    /// How a type is written in Lean, how its values stand in bytes, and how many these are.
    pub fn lean(&self, of: &str) -> Result<(String, String, u64)> {
        let of = self.itself(of);
        Ok(match of {
            "u8" => ("Nat".into(), ".little 1".into(), 1),
            "u16" => ("Nat".into(), ".little 2".into(), 2),
            "u32" => ("Nat".into(), ".little 4".into(), 4),
            "i32" => ("Int".into(), ".littleBits (.signed 32)".into(), 4),
            _ if self.structures.contains_key(of) => (of.into(), format!("{of}.layout"), self.size(of)?),
            _ => bail!("nobody knows the type `{of}`"),
        })
    }

    /// How a type is aligned: a number by its own size, and a structure as its members are.
    fn alignment(&self, of: &str) -> Result<u64> {
        let of = self.itself(of);
        match self.structures.get(of) {
            Some(own) => {
                let all = own.members.iter().map(|(_, of)| self.alignment(of)).collect::<Result<Vec<_>>>()?;
                let most = all.into_iter().max().context("a structure without members")?;
                Ok(own.packed.map_or(most, |packed| packed.min(most)))
            }
            None => Ok(self.lean(of)?.2),
        }
    }

    /// How many bytes a structure has. Its members follow one another without a gap, or it is refused: what stands in a gap nobody says.
    pub fn size(&self, name: &str) -> Result<u64> {
        let own = self.structure(name)?;
        let mut at = 0;
        for (member, of) in &own.members {
            let alignment = self.alignment(of)?;
            let alignment = own.packed.map_or(alignment, |packed| packed.min(alignment));
            ensure!(at % alignment == 0, "`{name}` has a gap before `{member}`");
            at += self.lean(of)?.2;
        }
        ensure!(at % self.alignment(name)? == 0, "`{name}` has a gap at its end");
        Ok(at)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "mod Win32 {\n#[packed(2)]\nstruct A {\n a: u16,\n b: LONG,\n}\nstruct B {\n x: u32,\n y: A,\n}\ntype LONG = FIXED;\ntype FIXED = i32;\nstruct E {\n u: union {\n  x: struct {\n   a: u8,\n  },\n },\n b: u8,\n}\nconst C: i32 = -1;\nconst D: PCSTR = \"x\";\n}\n";

    /// spec 066 FR18: a header has its structures, whose members are as large as their types, and its numbers.
    #[test]
    fn headers_are_read() {
        let header = Header::read(TEXT).unwrap();
        assert_eq!((header.size("A").unwrap(), header.number("C").unwrap()), (6, -1));
        assert_eq!(header.lean("LONG").unwrap(), ("Int".into(), ".littleBits (.signed 32)".into(), 4));
        // A union has no size here.
        assert!(header.structure("E").unwrap().members.len() == 2 && header.size("E").is_err());
        assert!(header.number("D").is_err() && header.structure("C").is_err() && header.lean("u64").is_err());
        // Ten bytes, of which the last two would be a gap; and one within without `packed`.
        assert!(header.size("B").is_err());
        assert!(Header::read(&TEXT.replace("#[packed(2)]\n", "")).unwrap().size("A").is_err());
        assert!(
            Header::read("struct A {\n a: u8,\n").is_err() && Header::read("struct A {\n a u8,\n}").is_err()
        );
    }
}
