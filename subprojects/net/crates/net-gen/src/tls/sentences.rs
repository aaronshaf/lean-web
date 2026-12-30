//! What sentences say of the structures of TLS that nobody writes down in its language: that a structure of DTLS is the one of TLS but for
//! a field, that a variant has another case, or what a field is that has no type of the language.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::presentation::{Block, Case, Field, Label, Member, Select, Type, Value};
use rfc_text::reading::Reading;

use super::SOURCES;
use super::world::{Key, Kind, World, add_cases, number_type, places};

/// A structure, by its namespace and its name.
type Name = (&'static str, &'static str);

/// What a sentence says of a structure.
enum What {
    /// It is the one with this name in this namespace, but that this field has the value in the sentence.
    But(&'static str, &'static str),
    /// Its definition gives this field a type that nobody defines: it is a byte, with the value in the sentence.
    Byte(&'static str),
    /// It has the cases of this one as well.
    CasesOf(Name),
    /// It has this case as well.
    Case(&'static str),
    /// It has cases for signatures that another text defines, and which are those of this case there. There they sign the parameters of
    /// one kind, and here those of another.
    Signatures(Name, &'static str, [&'static str; 2]),
}

struct Sentence {
    text: &'static str,
    section: &'static str,
    words: &'static str,
    of: Name,
    what: What,
}

const SENTENCES: [Sentence; 6] = [
    // `docs/spec-issues/tls-misspelled-number.md`
    Sentence {
        text: "rfc6066",
        section: "5",
        words: "The \"padding\" byte MUST be {n}.",
        of: ("Tls", "URLAndHash"),
        what: What::Byte("padding"),
    },
    Sentence {
        text: "rfc8422",
        section: "5.4",
        words: "SignatureAlgorithm is \"rsa\" for the ECDHE_RSA key exchange algorithm and \"anonymous\" for ECDH_anon. These cases are \
                defined in TLS.",
        of: ("Tls12", "Signature"),
        what: What::Signatures(
            ("Tls12", "ServerKeyExchange"),
            "dhe_rsa",
            ["ServerDHParams", "ServerECDHParams"],
        ),
    },
    Sentence {
        text: "rfc8879",
        section: "4",
        words: "If the peer has indicated that it supports compression, server and client MAY compress their corresponding Certificate \
                messages (Section 4.4.2 of [RFC8446]) and send them in the form of the CompressedCertificate message (replacing the \
                Certificate message).",
        of: ("Tls13", "Handshake"),
        what: What::Case("case compressed_certificate: CompressedCertificate;"),
    },
    Sentence {
        text: "rfc6347",
        section: "4.2",
        words: "With these exceptions, the DTLS message formats, flows, and logic are the same as those of TLS 1.2.",
        of: ("Dtls12", "Handshake"),
        what: What::CasesOf(("Tls12", "Handshake")),
    },
    Sentence {
        text: "rfc9147",
        section: "5",
        words: "With these exceptions, the DTLS message formats, flows, and logic are the same as those of TLS 1.3.",
        of: ("Dtls13", "DTLSHandshake"),
        what: What::CasesOf(("Tls13", "Handshake")),
    },
    Sentence {
        text: "rfc9147",
        section: "5.4",
        words: "The DTLS 1.3 ServerHello message is the same as the TLS 1.3 ServerHello message, except that the legacy_version field \
                is set to {n}, indicating DTLS 1.2.",
        of: ("Dtls13", "ServerHello"),
        what: What::But("Tls13", "legacy_version"),
    },
];

/// What stands in the holes of the sentences of a text.
pub fn read(name: &str, text: &mut Reading) -> Result<Vec<Vec<String>>> {
    let own = SENTENCES.iter().filter(|own| own.text == name);
    own.map(|own| text.says(&format!("§{}", own.section), own.words)).collect()
}

/// Puts what the sentences say into what the texts define. `values` are what stands in their holes, in the same order.
pub fn add(world: &mut World, values: &[(usize, &Vec<String>)]) -> Result<()> {
    for own in &SENTENCES {
        let text =
            SOURCES.iter().position(|source| source.text == own.text).context("a text without a source")?;
        let before = SENTENCES.iter().take_while(|other| !std::ptr::eq(*other, own));
        let before = before.filter(|other| other.text == own.text).count();
        let values =
            values.iter().filter(|(of, _)| *of == text).nth(before).context("a sentence that nobody read")?.1;
        own.add(world, text, values)
            .with_context(|| format!("{}, {}: {:?}", own.text, own.section, own.of))?;
    }
    Ok(())
}

impl Sentence {
    fn add(&self, world: &mut World, text: usize, values: &[String]) -> Result<()> {
        let of = |(space, name): Name| -> Key { (space, name.to_string()) };
        let own = places(text, self.section);
        let quoted =
            values.iter().fold(self.words.to_string(), |words, value| words.replacen("{n}", value, 1));
        if let What::But(space, field) = &self.what {
            let mut like =
                world.definitions.get(&of((*space, self.of.1))).context("nothing like it")?.clone();
            let member = field_of(&mut like.kind, field)?;
            member.value = Some(one_value(values)?);
            (member.comment, member.above) = (None, Vec::new());
            (like.space, like.places, like.comments) = (self.of.0, own, vec![quoted]);
            ensure!(world.definitions.insert(of(self.of), like).is_none(), "somebody defines it");
            return Ok(());
        }
        if let What::Byte(field) = &self.what {
            let mut own = world.definitions.get(&of(self.of)).context("nobody defines it")?.clone();
            let member = field_of(&mut own.kind, field)?;
            let Type::Named(written) = &member.of else { bail!("{field} has a structure") };
            let is_type = number_type(written).is_some() || written == "opaque";
            let is_defined = world.find(self.of.0, written).is_some();
            ensure!(!is_type && !is_defined, "{field} is a {written}, so nobody has to say what it is");
            own.note =
                Some(format!("The type of `{field}` is `{written}` there, which is none of the language."));
            member.of = Type::Named("uint8".to_string());
            ensure!(member.value.replace(one_value(values)?).is_none(), "{field} has a value");
            own.comments.push(quoted);
            world.definitions.insert(of(self.of), own);
            return Ok(());
        }
        let cases = match &self.what {
            What::But(..) | What::Byte(_) => bail!("it is no variant"),
            What::Case(case) => read_cases(case)?,
            What::CasesOf(other) => {
                let other = world.definitions.get(&of(*other)).context("nothing with its cases")?;
                variant(&other.kind)?.cases.clone()
            }
            What::Signatures(other, case, [there, here]) => {
                let other = world.definitions.get(&of(*other)).context("nothing with its cases")?;
                let is_it = |own: &&Case| own.labels().any(|label| *label == Label::Name((*case).into()));
                let case =
                    variant(&other.kind)?.cases.iter().find(is_it).with_context(|| format!("no {case}"))?;
                let is_signed = |member: &&Member| {
                    matches!(member, Member::Field(Field { operation: Some(_), of: Type::Structure(..), .. }))
                };
                let signed = case.members.iter().find(is_signed).context("a case that signs nothing")?;
                let words = Block::words(std::slice::from_ref(signed)).join(" ");
                ensure!(words.contains(there), "it does not sign {there}");
                let words = words.replacen(there, here, 1);
                let (signed, _) = words.rsplit_once('}').context("a structure without an end")?;
                read_cases(&format!("case rsa: {signed}}}; case anonymous: struct {{}};"))?
            }
        };
        let definition = world.definitions.get_mut(&of(self.of)).context("nobody defines it")?;
        let Kind::Structure(members, _) = &mut definition.kind else { bail!("it is no structure") };
        let mut more = members.clone();
        let select = more.iter_mut().find_map(|member| match member {
            Member::Select(select) => Some(select),
            _ => None,
        });
        select.context("it is no variant")?.cases = cases;
        add_cases(members, &more)?;
        definition.comments.push(quoted);
        if !definition.places.get(&text).is_some_and(|own| own.iter().any(|own| own == self.section)) {
            definition.places.entry(text).or_default().push(self.section.to_string());
        }
        Ok(())
    }
}

/// The field of a structure with this name.
fn field_of<'a>(kind: &'a mut Kind, name: &str) -> Result<&'a mut Field> {
    let Kind::Structure(members, _) = kind else { bail!("it is no structure") };
    match members.iter_mut().find(|member| member.name() == Some(name)) {
        Some(Member::Field(field)) => Ok(field),
        _ => bail!("no {name}"),
    }
}

/// What stands in the one hole of a sentence, as the value of a field.
fn one_value(values: &[String]) -> Result<Value> {
    let [value] = values else { bail!("{} values", values.len()) };
    let given = Block::read(&format!("uint16 own = {value};"))?;
    match &given.members[..] {
        [Member::Field(Field { value: Some(given), .. })] => Ok(given.clone()),
        _ => bail!("`{value}` is no value"),
    }
}

/// `case compressed_certificate: CompressedCertificate;`
fn read_cases(cases: &str) -> Result<Vec<Case>> {
    let block = Block::read(&format!("struct {{ select (on) {{ {cases} }}; }} S;"))?;
    let [Member::Field(Field { of: Type::Structure(_, members), .. })] = &block.members[..] else {
        bail!("`{cases}` are no cases")
    };
    let [Member::Select(select)] = &members[..] else { bail!("`{cases}` are no cases") };
    Ok(select.cases.clone())
}

fn variant(kind: &Kind) -> Result<&Select> {
    let Kind::Structure(members, _) = kind else { bail!("it is no structure") };
    let mut selects = members.iter().filter_map(|member| match member {
        Member::Select(select) => Some(select),
        _ => None,
    });
    selects.next().context("it is no variant")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn world(all: &[(&str, &str, &str)]) -> World {
        let mut world = World::default();
        for (text, section, definitions) in all {
            let text = SOURCES.iter().position(|source| source.text == *text).unwrap();
            for member in Block::read(definitions).unwrap().members {
                world.define(text, section, &member).unwrap();
            }
        }
        world
    }

    /// spec 069 FR1: what a sentence says of a structure is in it: the cases that another one has, those that nobody writes down, another
    /// value of a field, and that a field is a byte whose type nobody defines.
    #[test]
    fn sentences_add_to_structures() {
        let exchange = "struct { select (K) { case dhe_rsa: ServerDHParams params; digitally-signed struct { opaque a[32]; \
                        ServerDHParams params; } signed_params; }; } ServerKeyExchange;";
        let handshake =
            |cases: &str| format!("struct {{ HandshakeType t; select (HandshakeType) {{ {cases} }} body; }}");
        let mut own = world(&[
            ("rfc5246", "7.4", exchange),
            ("rfc5246", "7.4", &format!("{} Handshake;", handshake("case a: A; case b: B;"))),
            ("rfc8422", "5.4", "select (SignatureAlgorithm) { case ecdsa: opaque s[4]; } Signature;"),
            ("rfc9846", "4", &format!("{} Handshake;", handshake("case a: A;"))),
            (
                "rfc9846",
                "4",
                "struct { uint16 legacy_version = 0x0303; /* TLS v1.2 */ uint8 n; } ServerHello;",
            ),
            ("rfc6066", "5", "struct { unint8 padding; opaque SHA1Hash[20]; } URLAndHash;"),
            ("rfc6347", "4.3.2", &format!("{} Handshake;", handshake("case a: A; case c: C;"))),
            ("rfc9147", "5.2", &format!("{} DTLSHandshake;", handshake("case a: A;"))),
        ]);
        let text = |name: &str| SOURCES.iter().position(|source| source.text == name).unwrap();
        let (none, version, one) = (Vec::new(), vec!["0xfefd".to_string()], vec!["0x01".to_string()]);
        let values = [
            (text("rfc6066"), &one),
            (text("rfc8422"), &none),
            (text("rfc8879"), &none),
            (text("rfc6347"), &none),
            (text("rfc9147"), &none),
            (text("rfc9147"), &version),
        ];
        add(&mut own, &values).unwrap();
        let words = |space: &'static str, name: &str| match &own.definitions[&(space, name.to_string())].kind
        {
            Kind::Structure(members, _) => Block::words(members).join(" "),
            _ => String::new(),
        };
        let cases = |space: &'static str, name: &str| {
            words(space, name).split("case ").skip(1).map(|own| own.trim().to_string()).collect::<Vec<_>>()
        };
        assert_eq!(cases("Dtls12", "Handshake"), ["a : A ;", "c : C ;", "b : B ; } body ;"]);
        assert_eq!(
            cases("Dtls13", "DTLSHandshake"),
            ["a : A ;", "compressed_certificate : CompressedCertificate ; } body ;"]
        );
        let signed = &cases("Tls12", "Signature")[1..];
        assert!(
            signed[0].contains("ServerECDHParams params") && signed[1].starts_with("anonymous"),
            "{signed:?}"
        );
        assert_eq!(words("Dtls13", "ServerHello"), "uint16 legacy_version = 0xfefd ; uint8 n ;");
        assert_eq!(words("Tls13", "ServerHello"), "uint16 legacy_version = 0x0303 ; uint8 n ;");
        assert_eq!(words("Tls", "URLAndHash"), "uint8 padding = 0x01 ; opaque SHA1Hash [ 20 ] ;");
        let note = own.definitions[&("Tls", "URLAndHash".to_string())].note.clone();
        assert_eq!(
            note.as_deref(),
            Some("The type of `padding` is `unint8` there, which is none of the language.")
        );
        // Now it has one, and nobody has to say what it is.
        let error = format!("{:#}", add(&mut own, &values).unwrap_err());
        assert!(error.contains("padding is a uint8"), "{error}");
        assert!(add(&mut own, &values[..5]).is_err());
    }
}
