#![forbid(unsafe_code)]
//! What mbrotli says of files in the framing format of RFC 9841 §8, and files that it writes (spec 062 FR5, FR9): a line with a string of JSON for each line
//! with one, neither of which needs an escape, as `driver.c` has them. `driver.rs` compiles it with the pinned crates.
//!
//! Bytes are hexadecimal digits, and `-` stands for none.
//!
//! `read <known> <file>`: `error <its name>`, or `done|<metadata>|<resource>|…`, where a resource is `0|1 <hash or -> <metadata> <footer> <data>`, and
//! metadata is `<code>=<contents>,…`. `<known>` are the dictionaries that the user has, `<hash>=<bytes>,…`.
//!
//! `decode <dictionaries> <stream>`: `done <output>`, or `refused` for a dictionary and `error` for a stream. The dictionaries are `r<bytes>` or `s<bytes>`
//! for one that is written as RFC 9841 §5 has it, with commas between them.
//!
//! `serialize <transformation>,…`: a dictionary with the built-in words and these transformations, each `<prefix>:<operation>:<suffix>` in bytes, a number
//! and bytes, as mbrotli writes it.
//!
//! `write <quality> <window> <flags> <most bytes of a chunk> <codes> <known> <item> …`: a file, or `refused`. The flags are 1 for large windows, 2 for
//! a file with a footer, 4 for a central directory and 8 for repeated metadata, of which only the fields with some codes are repeated, if there are any.
//! An item is `raw:0|1:<hash>:<data>`, `brotli:0|1:<hash>:<data>`, `shared:0|1:<hash>:<references>:<data>`,
//! `metadata:<kind>:0|1:<fields>` or `padding:<count>`. A reference is `<how><what>`: `i` and `s` with a hash for a prefix and a stream that the user has,
//! `r` and `d` with the number of an item before for the same of a resource, and `c` for the chunk of one.

use std::io::{BufRead as _, Write as _};

use mbrotli::dictionary::{
    DecodeDictionary, DictionaryAttachment, DictionaryBuilder, DictionaryCombination, ListSelector, PreparedDictionary, SerializedDictionary,
    TransformList, TransformOperation,
};
use mbrotli::framing::{
    DictionaryId, DictionaryReference, DictionaryResolver, ExternalDictionaryRequest, FramedCompressor, FramedDecodeConfig, FramedDecodeError,
    FramedDecodeLimits, FramedDecompressor, FramedEncodeConfig, FramingConfig, Metadata, MetadataEncoding, MetadataField, MetadataKind,
    MetadataOptions, ResourceOptions,
};
use mbrotli::{DecoderConfig, Decompressor, EncoderConfig, Quality, Window};

/// Why an answer is `refused`.
type Refused = Box<dyn std::error::Error>;

fn bytes(word: &str) -> Vec<u8> {
    let digits = if word == "-" { "" } else { word };
    let pair = |i: usize| u8::from_str_radix(&digits[i..i + 2], 16).expect("hexadecimal digits");
    (0..digits.len()).step_by(2).map(pair).collect()
}

fn word(bytes: &[u8]) -> String {
    match bytes {
        [] => "-".to_string(),
        bytes => bytes.iter().map(|byte| format!("{byte:02x}")).collect(),
    }
}

/// Pairs of bytes, `<bytes>=<bytes>,…`.
fn pairs(word: &str) -> Vec<(Vec<u8>, Vec<u8>)> {
    let pair = |one: &str| one.split_once('=').map(|(a, b)| (bytes(a), bytes(b))).expect("two in a pair");
    if word == "-" { Vec::new() } else { word.split(',').map(pair).collect() }
}

fn id(bytes: &[u8]) -> DictionaryId {
    DictionaryId(bytes.try_into().expect("a hash has 32 bytes"))
}

/// The dictionaries that the user has, by their hashes.
struct Known(Vec<(Vec<u8>, Vec<u8>)>);

impl DictionaryResolver for Known {
    fn resolve(&self, request: ExternalDictionaryRequest) -> Option<&[u8]> {
        self.0.iter().find(|(hash, _)| *hash == request.id.0).map(|(_, bytes)| &bytes[..])
    }
}

fn read(known: &Known, file: &[u8]) -> String {
    let limits = FramedDecodeLimits {
        max_workspace_bytes: None,
        max_framing_bytes: None,
        max_dictionary_bytes: None,
        max_metadata_bytes: None,
        max_metadata_fields: None,
        max_resources: None,
        max_chunks: None,
        ..FramedDecodeLimits::default()
    };
    let mut decoder = FramedDecompressor::new(FramedDecodeConfig::default().with_limits(limits)).expect("a decoder");
    let found = match decoder.decompress_with_dictionaries(known, file) {
        Ok(found) => found,
        Err(why) => return format!("error {}", name(&why)),
    };
    let fields = |metadata: &mut dyn Iterator<Item = &Metadata>| {
        let one = |field: MetadataField<'_>| format!("{}={}", word(&field.code), word(field.value));
        let all: Vec<String> = metadata.flat_map(|own| own.fields().map(one).collect::<Vec<_>>()).collect();
        if all.is_empty() { "-".to_string() } else { all.join(",") }
    };
    let mut said = vec!["done".to_string(), fields(&mut found.global_metadata.iter())];
    said.extend(found.resources.iter().map(|own| {
        let hash = own.checksum.map_or("-".to_string(), |DictionaryId(hash)| word(&hash));
        let (before, behind) = (fields(&mut own.metadata.iter()), fields(&mut own.footer_metadata.iter()));
        format!("{} {hash} {before} {behind} {}", u8::from(own.hidden), word(&own.data))
    }));
    said.join("|")
}

fn decode(dictionaries: &str, stream: &[u8]) -> String {
    let own: Vec<(bool, Vec<u8>)> = dictionaries.split(',').map(|one| (one.starts_with('s'), bytes(&one[1..]))).collect();
    let kinds = own.iter().map(|(is_serialized, _)| if *is_serialized { DictionaryAttachment::Serialized } else { DictionaryAttachment::Raw });
    let attached: Vec<DictionaryAttachment<'_>> = kinds.zip(&own).map(|(kind, (_, bytes))| kind(bytes)).collect();
    let Ok(dictionary) = DecodeDictionary::new(&attached, Default::default()) else { return "refused".to_string() };
    let mut decoder = Decompressor::new(DecoderConfig::default()).expect("a decoder");
    decoder.decompress_with_dictionary(&dictionary, stream).map_or("error".to_string(), |output| format!("done {}", word(&output)))
}

fn serialize(transformations: &str) -> Result<Vec<u8>, Refused> {
    let mut list = TransformList::builder();
    for one in transformations.split(',') {
        let [before, operation, behind] = one.split(':').collect::<Vec<_>>()[..] else { return Err("three parts".into()) };
        let operation = match operation {
            "0" => TransformOperation::Identity,
            "10" => TransformOperation::FermentFirst,
            "11" => TransformOperation::FermentAll,
            other => return Err(format!("no operation {other} here").into()),
        };
        list = list.add_transform(&bytes(before)[..], operation, &bytes(behind)[..]);
    }
    let own = DictionaryCombination::new(ListSelector::Builtin, ListSelector::Custom(0));
    Ok(SerializedDictionary::builder().add_transform_list(list.build()?).add_combination(own).build()?.to_bytes())
}

/// What an error is called, without where it is.
fn name(why: &FramedDecodeError) -> String {
    let said = match why {
        FramedDecodeError::Decode { source, .. } => format!("Decode {source:?}"),
        FramedDecodeError::Dictionary { source, .. } => format!("Dictionary {source:?}"),
        why => format!("{why:?}"),
    };
    let first = said.split(['(', '{']).next().unwrap_or_default().trim().to_string();
    let kind = said.split_once("kind: ").map(|(_, kind)| kind.trim_matches([' ', '}', ')']).to_string());
    [Some(first), kind].into_iter().flatten().collect::<Vec<_>>().join(".").replace(['"', '\\'], "")
}

fn write<'a>(mut words: impl Iterator<Item = &'a str>) -> Result<Vec<u8>, Refused> {
    let mut next = || words.next().expect("a word is missing");
    let quality = Quality::try_from(next().parse::<u8>()?)?;
    let bits: u8 = next().parse()?;
    let flags: u8 = next().parse()?;
    let window = if flags & 1 != 0 { Window::large(bits)? } else { Window::standard(bits)? };
    let framing = FramingConfig {
        container: flags & 2 != 0,
        central_directory: flags & 4 != 0,
        repeat_metadata: flags & 8 != 0,
        chunk_bytes: next().parse()?,
        ..FramingConfig::default()
    };
    let codes: Vec<[u8; 2]> = bytes(next()).chunks(2).map(|code| [code[0], code[1]]).collect();
    let known = Known(pairs(next()));
    let encoder = EncoderConfig::default().with_quality(quality).with_window(window);
    let mut compressor = FramedCompressor::new(FramedEncodeConfig::default().with_encoder_config(encoder).with_framing_config(framing))?;
    let mut writer = compressor.framed_writer(Vec::new(), Default::default())?;
    if !codes.is_empty() {
        writer.repeat_metadata_fields(&codes)?;
    }
    // Where the chunk of each item begins, and what it has.
    let mut items: Vec<(u64, Vec<u8>)> = Vec::new();
    for item in words {
        let at = writer.next_chunk_offset();
        let parts: Vec<&str> = item.split(':').collect();
        let options = || {
            let hash = bytes(parts[2]);
            ResourceOptions { hidden: parts[1] == "1", id: (!hash.is_empty()).then(|| id(&hash)) }
        };
        let contents = match parts[0] {
            "raw" | "brotli" | "shared" => {
                let data = bytes(parts[parts.len() - 1]);
                let made;
                let mut resource = match parts[0] {
                    "raw" => writer.uncompressed_resource(options())?,
                    "brotli" => writer.resource(options(), Default::default())?,
                    _ => {
                        let (dictionary, references) = dictionaries(parts[3], &known, &items)?;
                        made = dictionary;
                        writer.resource_with_dictionary(options(), Default::default(), &made, &references)?
                    }
                };
                resource.write_all(&data)?;
                resource.try_finish()?;
                data
            }
            "metadata" => {
                let kind = [MetadataKind::Resource, MetadataKind::Footer, MetadataKind::Global][parts[1].parse::<usize>()?];
                let encoding = if parts[2] == "1" { MetadataEncoding::Brotli } else { MetadataEncoding::Uncompressed };
                let own = pairs(parts[3]);
                let fields: Vec<MetadataField<'_>> =
                    own.iter().map(|(code, value)| MetadataField { code: [code[0], code[1]], value }).collect();
                writer.metadata_with_options(kind, &fields, MetadataOptions { encoding, repeated_encoding: encoding })?;
                Vec::new()
            }
            _ => {
                writer.padding(parts[1].parse()?)?;
                Vec::new()
            }
        };
        items.push((at, contents));
    }
    writer.finish().map_err(|why| why.error.to_string().into())
}

/// What some references say, and what they stand for together.
fn dictionaries(word: &str, known: &Known, items: &[(u64, Vec<u8>)]) -> Result<(PreparedDictionary, Vec<DictionaryReference>), Refused> {
    let (mut builder, mut references) = (DictionaryBuilder::default(), Vec::new());
    for one in word.split(',') {
        let (how, what) = one.split_at(1);
        let of_the_user = || {
            let hash = bytes(what);
            let found = known.0.iter().find(|(own, _)| *own == hash).map(|(_, bytes)| bytes.clone());
            (id(&hash), found.expect("a dictionary that the user has"))
        };
        let of_the_file = || items[what.parse::<usize>().expect("the number of an item")].clone();
        let (reference, contents) = match how {
            "i" | "s" => {
                let (hash, contents) = of_the_user();
                let kind = if how == "i" { DictionaryReference::PrefixId } else { DictionaryReference::SerializedId };
                (kind(hash), contents)
            }
            _ => {
                let (at, contents) = of_the_file();
                let kind = match how {
                    "r" => DictionaryReference::PrefixResource,
                    "d" => DictionaryReference::SerializedResource,
                    _ => DictionaryReference::PrefixChunk,
                };
                (kind(at), contents)
            }
        };
        builder = match how {
            "s" | "d" => builder.add_serialized(&SerializedDictionary::try_from(&contents[..])?),
            _ => builder.add_prefix(contents),
        };
        references.push(reference);
    }
    Ok((builder.build()?, references))
}

fn main() {
    let mut out = std::io::stdout().lock();
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("a line");
        let mut words = line.trim_matches('"').split(' ');
        let said = match words.next() {
            Some("read") => {
                let mut next = || words.next().expect("a word is missing");
                read(&Known(pairs(next())), &bytes(next()))
            }
            Some("decode") => {
                let mut next = || words.next().expect("a word is missing");
                decode(next(), &bytes(next()))
            }
            Some("serialize") => {
                let said = serialize(words.next().expect("a word is missing"));
                said.map_or_else(|why| format!("error {why}"), |bytes| word(&bytes))
            }
            Some("write") => write(words).map_or("refused".to_string(), |file| word(&file)),
            _ => panic!("no such question"),
        };
        writeln!(out, "\"{said}\"").and_then(|()| out.flush()).expect("writing");
    }
}
