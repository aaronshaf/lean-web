//! What is read of a file, in a form in which two readers can be compared.

use flate2::Crc;
use pdf_text::{Dictionary, File, Object};
use serde::{Deserialize, Serialize};

/// What both readers say of a file.
#[derive(Clone, Debug, Default, PartialEq, Deserialize, Serialize)]
#[serde(default)]
pub struct Contents {
    /// Every object with its number and the one that its value gives.
    pub objects: Vec<(u32, u32)>,
    pub pages: Vec<Page>,
}

/// The number of its object, how far it is turned, in quarters, and the part of it that is shown: its left, bottom, right and top.
pub type Page = (u32, u8, String);

impl Contents {
    pub fn of(file: &File) -> anyhow::Result<Contents> {
        let pages = file.pages()?.into_iter().map(|page| {
            let bounds: Vec<String> = page.bounds.iter().map(|x| decimal(*x)).collect();
            (page.number, page.quarters, bounds.join(" "))
        });
        let objects = file.numbers().map(|n| (n, number(file, n))).collect();
        Ok(Contents { objects, pages: pages.collect() })
    }

    /// What of this is not in another reader's, if something isn't.
    pub fn unlike(&self, other: &Contents) -> Option<String> {
        let differs = |a: &[(u32, u32)], b: &[(u32, u32)]| {
            let is_other = |one: &&(u32, u32)| b.binary_search(one).is_err();
            a.iter().filter(is_other).map(|(number, _)| *number).collect::<Vec<_>>()
        };
        let mut others = differs(&self.objects, &other.objects);
        others.extend(differs(&other.objects, &self.objects));
        others.sort_unstable();
        others.dedup();
        if let Some(first) = others.first() {
            return Some(format!(
                "{} objects are not what `pdf-text` reads, the first is {first}",
                others.len()
            ));
        }
        let page = (0..self.pages.len().max(other.pages.len()))
            .find(|page| self.pages.get(*page) != other.pages.get(*page))?;
        Some(format!("page {} is not what `pdf-text` reads", page + 1))
    }
}

/// As many digits as say which one it is; `-0.0` is 0.
fn decimal(x: f64) -> String {
    (if x == 0.0 { 0.0 } else { x }).to_string()
}

/// A number that the value of an object gives: that of its bytes, written in one way, as `Pdf.Run.Main` does it too. A stream has its data there
/// without their filters, up to one of pictures, which `pdf-text` doesn't read, with the names of those that are left; and not how many bytes they
/// are in the file: encrypted data are more.
fn number(file: &File, number: u32) -> u32 {
    let mut out = Vec::new();
    match file.object(number) {
        Ok(Object::Stream(mut stream)) => {
            let data = file.unpacked(&stream);
            stream.dictionary.remove("Length");
            entries(&stream.dictionary, &mut out);
            match data {
                Ok((data, left)) => {
                    out.extend(format!("stream {} {}", sum(&data), left.join(" ")).into_bytes())
                }
                Err(_) => out.extend(b"stream"),
            }
        }
        Ok(object) => write(&object, &mut out),
        Err(_) => out.extend(b"nothing"),
    }
    sum(&out)
}

fn sum(bytes: &[u8]) -> u32 {
    let mut crc = Crc::new();
    crc.update(bytes);
    crc.sum()
}

fn write(object: &Object, out: &mut Vec<u8>) {
    let word = match object {
        Object::Null => "null ".to_string(),
        Object::Bool(value) => format!("{value} "),
        Object::Integer(n) => format!("{n} "),
        Object::Real(x) => format!("{} ", decimal(*x)),
        Object::String(bytes) => {
            let digits: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
            format!("({digits}) ")
        }
        Object::Name(name) => format!("/{name} "),
        Object::Reference(number) => format!("{number} R "),
        Object::Word(word) => format!("{word}? "),
        Object::Array(items) => {
            out.extend(b"[ ");
            items.iter().for_each(|item| write(item, out));
            "] ".to_string()
        }
        Object::Dictionary(dictionary) => return entries(dictionary, out),
        Object::Stream(_) => "stream? ".to_string(),
    };
    out.extend(word.into_bytes());
}

/// The entries in the order of their keys.
fn entries(dictionary: &Dictionary, out: &mut Vec<u8>) {
    out.extend(b"<< ");
    for (key, value) in dictionary {
        out.extend(format!("/{key} ").into_bytes());
        write(value, out);
    }
    out.extend(b">> ");
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 070 FR21: two readers have the same objects and the same pages, or what differs first is said.
    #[test]
    fn what_differs_is_said() {
        let page = |number: u32, quarters: u8| (number, quarters, "0 0 9 9".to_string());
        let of = |objects: &[(u32, u32)], pages: &[Page]| Contents {
            objects: objects.to_vec(),
            pages: pages.to_vec(),
        };
        let own = of(&[(1, 7), (2, 8)], &[page(1, 0), page(2, 1)]);
        assert_eq!(own.unlike(&own), None);
        let why = |other: Contents| own.unlike(&other).unwrap_or_default();
        let objects = why(of(&[(1, 7), (2, 9), (3, 1)], &own.pages));
        assert_eq!(objects, "2 objects are not what `pdf-text` reads, the first is 2");
        let second = "page 2 is not what `pdf-text` reads";
        assert_eq!(why(of(&own.objects, &[page(1, 0), page(2, 0)])), second);
        assert_eq!(why(of(&own.objects, &[page(1, 0)])), second);
    }

    /// spec 070 FR21: an object is written in one way, whichever its file has.
    #[test]
    fn objects_are_written_in_one_way() {
        let of = |object: Object| {
            let mut out = Vec::new();
            write(&object, &mut out);
            String::from_utf8(out).unwrap()
        };
        let name = |name: &str| Object::Name(name.to_string());
        let dictionary = Dictionary::from([
            (
                "B".to_string(),
                Object::Array(vec![Object::Real(-0.0), Object::Real(1.50), Object::Reference(7)]),
            ),
            ("A".to_string(), Object::String(vec![0, 0xAB])),
        ]);
        assert_eq!(of(Object::Dictionary(dictionary)), "<< /A (00ab) /B [ 0 1.5 7 R ] >> ");
        assert_eq!(
            of(Object::Array(vec![name("é"), Object::Integer(-3), Object::Bool(true)])),
            "[ /é -3 true ] "
        );
    }
}
