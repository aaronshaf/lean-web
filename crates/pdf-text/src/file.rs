//! A PDF as a file (ISO 32000-1, 7.5): where its objects are, and the streams among them.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use anyhow::{Context as _, Result, bail, ensure};

use crate::crypt::Key;
use crate::filter;
use crate::object::{Dictionary, Object, Reader, Stream};

/// Where an object is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    At(usize),
    /// In a stream of objects, which has that number, as the one with that index.
    In(u32, usize),
}

pub struct File {
    bytes: Vec<u8>,
    /// None for an object that is free.
    places: BTreeMap<u32, Option<Place>>,
    pub trailer: Dictionary,
    streams: RefCell<BTreeMap<u32, Rc<Vec<Object>>>>,
    /// Of a file that is encrypted, once it is known.
    key: Option<Key>,
}

/// A page with what it inherits (7.7.3.4).
#[derive(Clone, Debug)]
pub struct Page {
    /// The number of its object.
    pub number: u32,
    pub entries: Dictionary,
    pub resources: Dictionary,
    /// Left, bottom, right and top.
    pub bounds: [f64; 4],
    /// How far it is turned clockwise when it is shown, in quarters.
    pub quarters: u8,
}

/// So deep are references to references, and trees of pages, at most.
const DEEPEST: usize = 64;

impl File {
    pub fn read(bytes: Vec<u8>) -> Result<File> {
        let start = position(&bytes, b"startxref", true).context("no `startxref`: is it a PDF?")?;
        let at = Reader::new(&bytes, start + 9).next()?.and_then(|n| n.integer());
        let mut file = File {
            places: BTreeMap::new(),
            trailer: Dictionary::new(),
            streams: RefCell::default(),
            bytes,
            key: None,
        };
        let mut next = vec![usize::try_from(at.context("no number behind `startxref`")?)?];
        let mut seen = BTreeSet::new();
        // The newest part comes first, and what it says of an object counts.
        while let Some(at) = next.pop() {
            if !seen.insert(at) {
                continue;
            }
            let trailer = file.part(at).with_context(|| format!("the cross references at {at}"))?;
            for key in ["Prev", "XRefStm"] {
                if let Some(at) = trailer.get(key).and_then(Object::integer) {
                    next.push(usize::try_from(at)?);
                }
            }
            for (key, value) in trailer {
                file.trailer.entry(key).or_insert(value);
            }
        }
        // Its own dictionary is the only one whose strings are open.
        if let Some(encrypt) = file.trailer.get("Encrypt") {
            let own = file.resolve(encrypt)?;
            file.key = Some(Key::of(own.dictionary().context("no dictionary behind `Encrypt`")?)?);
        }
        Ok(file)
    }

    /// Read a table of cross references, or a stream of them, and give its trailer.
    fn part(&mut self, at: usize) -> Result<Dictionary> {
        let mut reader = Reader::new(&self.bytes, at);
        if !reader.eat("xref") {
            return self.stream_of_places(at);
        }
        let mut found: Vec<(u32, Option<Place>)> = Vec::new();
        while !reader.eat("trailer") {
            let number = |reader: &mut Reader| -> Result<usize> {
                let n = reader.next()?.and_then(|n| n.integer()).context("no number in the table")?;
                Ok(usize::try_from(n)?)
            };
            let (first, count) = (number(&mut reader)?, number(&mut reader)?);
            for n in first..first + count {
                let at = number(&mut reader)?;
                number(&mut reader)?;
                let place = if reader.eat("n") {
                    Some(Place::At(at))
                } else {
                    ensure!(reader.eat("f"), "the entry of the object {n} is none");
                    None
                };
                found.push((u32::try_from(n)?, place));
            }
        }
        let trailer = reader.next()?;
        for (n, place) in found {
            self.places.entry(n).or_insert(place);
        }
        match trailer {
            Some(Object::Dictionary(trailer)) => Ok(trailer),
            _ => bail!("no trailer"),
        }
    }

    /// A stream of cross references (7.5.8).
    fn stream_of_places(&mut self, at: usize) -> Result<Dictionary> {
        let (_, object) = self.object_at(at)?;
        let Object::Stream(stream) = object else { bail!("neither a table nor a stream") };
        let data = self.contents(&stream)?;
        let entries = &stream.dictionary;
        let numbers = |key: &str| -> Option<Vec<usize>> {
            let all = entries.get(key)?.array()?.iter();
            all.map(|n| n.integer().and_then(|n| usize::try_from(n).ok())).collect()
        };
        let widths = numbers("W").filter(|widths| widths.len() == 3).context("no widths of the fields")?;
        let size = entries.get("Size").and_then(Object::integer).context("no size")?;
        let index = numbers("Index").unwrap_or_else(|| vec![0, usize::try_from(size).unwrap_or(0)]);
        let mut rows = data.chunks_exact(widths.iter().sum::<usize>().max(1));
        for [first, count] in index.as_chunks().0 {
            for n in *first..first + count {
                let row = rows.next().with_context(|| format!("no entry for the object {n}"))?;
                let field = |i: usize| {
                    let from: usize = widths[..i].iter().sum();
                    row[from..from + widths[i]].iter().fold(0_usize, |value, b| value << 8 | usize::from(*b))
                };
                // With no width for its kind, an entry has none, and is of the kind 1 (7.5.8.2, table 17).
                let kind = if widths[0] == 0 { 1 } else { field(0) };
                let place = match kind {
                    0 => None,
                    1 => Some(Place::At(field(1))),
                    2 => Some(Place::In(u32::try_from(field(1))?, field(2))),
                    // A kind that is not known yet is as if there were nothing (7.5.8.3).
                    _ => None,
                };
                self.places.entry(u32::try_from(n)?).or_insert(place);
            }
        }
        Ok(stream.dictionary)
    }

    /// `12 0 obj … endobj`, with its number.
    fn object_at(&self, at: usize) -> Result<(u32, Object)> {
        let mut reader = Reader::new(&self.bytes, at);
        let number = reader.next()?.and_then(|n| n.integer()).context("no number of an object")?;
        reader.next()?;
        ensure!(reader.eat("obj"), "no object at {at}");
        let object = reader.next()?.context("nothing in the object")?;
        let Object::Dictionary(dictionary) = object else { return Ok((u32::try_from(number)?, object)) };
        if !reader.eat("stream") {
            return Ok((u32::try_from(number)?, Object::Dictionary(dictionary)));
        }
        // An end of a line is behind it: both signs, or only the second.
        reader.at += usize::from(reader.peek() == Some(b'\r'));
        reader.at += usize::from(reader.peek() == Some(b'\n'));
        Ok((u32::try_from(number)?, Object::Stream(Stream { dictionary, at: reader.at })))
    }

    /// The numbers of all objects, from the least on.
    pub fn numbers(&self) -> impl Iterator<Item = u32> {
        self.places.iter().filter(|(_, place)| place.is_some()).map(|(number, _)| *number)
    }

    pub fn object(&self, number: u32) -> Result<Object> {
        match self.places.get(&number).copied().flatten() {
            // What leads to an object that is not there leads to nothing, and is no mistake (7.3.10).
            None => Ok(Object::Null),
            Some(Place::At(at)) => {
                let (own, object) =
                    self.object_at(at).with_context(|| format!("the object {number}, at {at}"))?;
                ensure!(own == number, "the object {own} is where {number} should be");
                Ok(match &self.key {
                    Some(key) => key.open_all(object),
                    None => object,
                })
            }
            Some(Place::In(stream, index)) => {
                let objects = self.objects_in(stream).with_context(|| format!("the objects in {stream}"))?;
                Ok(objects.get(index).cloned().unwrap_or(Object::Null))
            }
        }
    }

    /// What a stream of objects has (7.5.7).
    fn objects_in(&self, number: u32) -> Result<Rc<Vec<Object>>> {
        if let Some(all) = self.streams.borrow().get(&number) {
            return Ok(all.clone());
        }
        ensure!(
            matches!(self.places.get(&number), Some(Some(Place::At(_)))),
            "a stream of objects in another one"
        );
        let Object::Stream(stream) = self.object(number)? else { bail!("no stream") };
        let data = self.contents(&stream)?;
        let entry = |key: &str| -> Result<usize> {
            let n = self.get(&stream.dictionary, key)?.and_then(|n| n.integer());
            Ok(usize::try_from(n.with_context(|| format!("no `{key}`"))?)?)
        };
        let (count, first) = (entry("N")?, entry("First")?);
        let mut head = Reader::new(&data, 0);
        let mut all = Vec::with_capacity(count);
        for _ in 0..count {
            head.next()?;
            let at = head.next()?.and_then(|n| n.integer()).context("no place of an object")?;
            let object = Reader::new(&data, first + usize::try_from(at)?).next()?;
            all.push(object.unwrap_or(Object::Null));
        }
        let all = Rc::new(all);
        self.streams.borrow_mut().insert(number, all.clone());
        Ok(all)
    }

    /// The object itself, where it can be a reference to one.
    pub fn resolve(&self, object: &Object) -> Result<Object> {
        let mut object = object.clone();
        for _ in 0..DEEPEST {
            let Object::Reference(number) = object else { return Ok(object) };
            object = self.object(number)?;
        }
        bail!("references without an end")
    }

    /// An entry of a dictionary, if it is there.
    pub fn get(&self, dictionary: &Dictionary, key: &str) -> Result<Option<Object>> {
        let Some(value) = dictionary.get(key) else { return Ok(None) };
        Ok(Some(self.resolve(value)?).filter(|value| *value != Object::Null))
    }

    /// An entry that is a dictionary; an empty one where there is none.
    pub fn dictionary(&self, of: &Dictionary, key: &str) -> Result<Dictionary> {
        Ok(self.get(of, key)?.and_then(|value| value.dictionary().cloned()).unwrap_or_default())
    }

    /// The bytes of a stream, without its filters.
    pub fn contents(&self, stream: &Stream) -> Result<Vec<u8>> {
        let (data, left) = self.unpacked(stream)?;
        ensure!(left.is_empty(), "the filter {} is not read", left.join(", "));
        Ok(data)
    }

    /// The bytes of a stream as they are in front of the first filter of pictures, and the names of that one and of those behind it.
    pub fn unpacked(&self, stream: &Stream) -> Result<(Vec<u8>, Vec<String>)> {
        let length = self.get(&stream.dictionary, "Length")?.and_then(|n| n.integer());
        let end = length.and_then(|n| stream.at.checked_add(usize::try_from(n).ok()?));
        let is_end =
            |end: &usize| *end <= self.bytes.len() && Reader::new(&self.bytes, *end).eat("endstream");
        // A length can be wrong, and then the stream goes up to the word that ends it.
        let end = match end.filter(is_end) {
            Some(end) => end,
            None => {
                let rest = position(&self.bytes[stream.at..], b"endstream", false);
                stream.at + rest.context("a stream without an end")?
            }
        };
        let list = |object: Option<Object>| -> Result<Vec<Object>> {
            match object {
                None => Ok(vec![]),
                Some(Object::Array(all)) => all.iter().map(|one| self.resolve(one)).collect(),
                Some(one) => Ok(vec![one]),
            }
        };
        let filters = list(self.get(&stream.dictionary, "Filter")?)?;
        let parameters = list(self.get(&stream.dictionary, "DecodeParms")?)?;
        let mut data = self.bytes[stream.at..end].to_vec();
        if let Some(key) = &self.key {
            data = key.open(&data);
        }
        let names =
            filters.iter().map(|filter| Ok(filter.name().context("a filter without a name")?.to_string()));
        let names: Vec<String> = names.collect::<Result<_>>()?;
        let end = names.iter().position(|name| filter::is_of_pictures(name)).unwrap_or(names.len());
        for (i, name) in names[..end].iter().enumerate() {
            let parameters = parameters.get(i).and_then(Object::dictionary).cloned().unwrap_or_default();
            data = filter::apply(name, &parameters, &data)?;
        }
        Ok((data, names[end..].to_vec()))
    }

    pub fn pages(&self) -> Result<Vec<Page>> {
        let root = self.dictionary(&self.trailer, "Root")?;
        let mut pages = Vec::new();
        let tree = root.get("Pages").context("no pages")?;
        self.pages_below(tree, &Dictionary::new(), 0, &mut pages)?;
        Ok(pages)
    }

    fn pages_below(
        &self,
        node: &Object,
        inherited: &Dictionary,
        depth: usize,
        found: &mut Vec<Page>,
    ) -> Result<()> {
        ensure!(depth < DEEPEST, "pages below pages without an end");
        let Object::Reference(number) = *node else { bail!("a page that is no reference") };
        let node = self.object(number)?;
        let entries = node.dictionary().context("a page that is no dictionary")?;
        let mut own = inherited.clone();
        for key in ["Resources", "MediaBox", "CropBox", "Rotate"] {
            if let Some(value) = entries.get(key) {
                own.insert(key.to_string(), value.clone());
            }
        }
        if let Some(kids) = self.get(entries, "Kids")? {
            for kid in kids.array().context("kids that are no array")? {
                self.pages_below(kid, &own, depth + 1, found)?;
            }
            return Ok(());
        }
        let bounds = self.get(&own, "CropBox")?.or(self.get(&own, "MediaBox")?);
        let bounds = bounds.context("a page without bounds")?;
        let bounds: Vec<f64> = bounds
            .array()
            .unwrap_or_default()
            .iter()
            .map(|n| self.resolve(n).ok().and_then(|n| n.number()).context("a bound that is no number"))
            .collect::<Result<_>>()?;
        let [a, b, c, d] = bounds[..] else { bail!("{} bounds of a page", bounds.len()) };
        let angle = self.get(&own, "Rotate")?.and_then(|n| n.integer()).unwrap_or(0).rem_euclid(360);
        found.push(Page {
            number,
            entries: entries.clone(),
            resources: self.dictionary(&own, "Resources")?,
            bounds: [a.min(c), b.min(d), a.max(c), b.max(d)],
            quarters: (angle / 90) as u8,
        });
        Ok(())
    }

    /// The operators of a page: its streams one after the other, with a space between them (7.8.2).
    pub fn contents_of(&self, page: &Page) -> Result<Vec<u8>> {
        let mut all = Vec::new();
        let parts = match self.get(&page.entries, "Contents")? {
            None => vec![],
            Some(Object::Array(parts)) => parts,
            Some(one) => vec![one],
        };
        for part in &parts {
            if let Object::Stream(stream) = self.resolve(part)? {
                all.extend(self.contents(&stream)?);
                all.push(b'\n');
            }
        }
        Ok(all)
    }
}

/// Where `word` is: the first place, or the last.
fn position(bytes: &[u8], word: &[u8], is_last: bool) -> Option<usize> {
    let mut places = 0..bytes.len().checked_sub(word.len())? + 1;
    let is_here = |at: &usize| bytes[*at..].starts_with(word);
    if is_last { places.rev().find(is_here) } else { places.find(is_here) }
}
