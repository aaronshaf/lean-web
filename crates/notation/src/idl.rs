//! The IDL of the web standards (Web IDL §2): what their pages declare, as data.
//!
//! A standard's IDL is spread over its page in blocks, and an interface over several standards: partial
//! interfaces, and mixins that others include. `Idl::read` takes all blocks of a page; `Idl::interface`
//! puts an interface together.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};

use crate::whatwg::{Element, Node};

/// The extended attributes there are, for which what a page sees of each is known. An unknown one is refused: it may
/// be why a read-only attribute can be assigned to (spec 020 FR16).
const KNOWN: &[&str] = &[
    // Where something is, which `exposed` decides. A page of ours is a secure context, and not cross-origin isolated.
    "Exposed",
    "SecureContext",
    "CrossOriginIsolated",
    // What Web IDL's algorithms ask for: a field of the declaration, or a list that it is in (`bindings.rs`).
    "Default",
    "Global",
    "HTMLConstructor",
    "LegacyFactoryFunction",
    "LegacyLenientSetter",
    "LegacyLenientThis",
    "LegacyNamespace",
    "LegacyNoInterfaceObject",
    "LegacyNullToEmptyString",
    "LegacyOverrideBuiltIns",
    "LegacyTreatNonObjectAsNull",
    "LegacyUnenumerableNamedProperties",
    "LegacyUnforgeable",
    "LegacyWindowAlias",
    "PutForwards",
    "Replaceable",
    "Unscopable",
    // Conversions that are not transcribed: a run that needs one stops.
    "AllowResizable",
    "AllowShared",
    "Clamp",
    "EnforceRange",
    // What the steps of a member do, which are transcribed or stop a run.
    "NewObject",
    "Reflect",
    "ReflectDefault",
    "ReflectNonNegative",
    "ReflectPositive",
    "ReflectPositiveWithFallback",
    "ReflectRange",
    "ReflectSetter",
    "ReflectURL",
    "SameObject",
    "URL",
    "WebGLHandlesContextLoss",
    // Custom elements, structured clones and agent clusters, which are not modeled.
    "CEReactions",
    "SameAgentCluster",
    "Serializable",
    "Transferable",
];

/// What extended attributes were called before Web IDL gave them the names of today.
const RENAMED: &[(&str, &str)] = &[
    ("LenientSetter", "LegacyLenientSetter"),
    ("LenientThis", "LegacyLenientThis"),
    ("NamedConstructor", "LegacyFactoryFunction"),
    ("NoInterfaceObject", "LegacyNoInterfaceObject"),
    ("OverrideBuiltins", "LegacyOverrideBuiltIns"),
    ("TreatNonObjectAsNull", "LegacyTreatNonObjectAsNull"),
    ("Unforgeable", "LegacyUnforgeable"),
];

/// An extended attribute: `[Exposed=(Window,Worker)]`, `[PutForwards=href]`, `[Reflect="class"]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Extended {
    pub name: String,
    /// What follows the `=`: one identifier, string or `*`, or a list of them.
    pub values: Vec<String>,
    /// The arguments: `[LegacyFactoryFunction=Image(…)]`.
    pub arguments: Vec<Argument>,
}

/// A type, with the extended attributes that apply to it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Type {
    pub kind: Kind,
    pub extended: Vec<Extended>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// An interface, a dictionary, an enumeration, a callback, or a typedef.
    Named(String),
    /// `any`, `undefined`, `boolean`, `object`, `symbol`, `bigint`, `DOMString`, `USVString`, `ByteString`.
    Plain(String),
    /// The bit length, and whether it is signed.
    Integer(u32, bool),
    /// Whether it is unrestricted, and whether it is a `float`.
    Float(bool, bool),
    Nullable(Box<Type>),
    Union(Vec<Type>),
    /// `sequence`, `Promise`, `record`, `FrozenArray`, `ObservableArray`, `async_sequence`.
    Of(String, Vec<Type>),
}

/// A default value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Null,
    Undefined,
    Bool(bool),
    /// As it is written.
    Number(String),
    Text(String),
    /// `[]`
    List,
    /// `{}`
    Dictionary,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Argument {
    pub name: String,
    pub ty: Type,
    pub optional: bool,
    pub variadic: bool,
    pub default: Option<Value>,
}

/// A member of an interface, a mixin or a namespace. Two are the same wherever they lead.
#[derive(Clone, Debug)]
pub struct Member {
    pub kind: MemberKind,
    pub extended: Vec<Extended>,
    pub is_static: bool,
    /// The interface or the mixin it is declared in.
    pub of: String,
    /// The definition that its name leads to, or is: `dom#dom-node-appendchild`.
    pub link: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MemberKind {
    Constant {
        name: String,
        ty: Type,
        value: Value,
    },
    Attribute {
        name: String,
        ty: Type,
        read_only: bool,
    },
    /// `special` is `getter`, `setter`, `deleter` or `stringifier`; the name can be empty then.
    Operation {
        name: String,
        returns: Type,
        arguments: Vec<Argument>,
        special: Option<String>,
    },
    Constructor {
        arguments: Vec<Argument>,
    },
    /// `iterable` for a value iterator, `pair iterable` for a pair iterator, `async_iterable` and `pair
    /// async_iterable`, `maplike`, `setlike`.
    Collection(String),
    /// `stringifier;`
    Stringifier,
}

impl PartialEq for Member {
    fn eq(&self, other: &Member) -> bool {
        (&self.kind, &self.extended, self.is_static, &self.of)
            == (&other.kind, &other.extended, other.is_static, &other.of)
    }
}

impl Eq for Member {}

impl Member {
    /// The identifier; empty for a member without one.
    pub fn name(&self) -> &str {
        match &self.kind {
            MemberKind::Constant { name, .. }
            | MemberKind::Attribute { name, .. }
            | MemberKind::Operation { name, .. } => name,
            _ => "",
        }
    }
}

/// An interface with everything its partial definitions and its mixins add.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Interface {
    pub name: String,
    pub parent: Option<String>,
    pub extended: Vec<Extended>,
    pub members: Vec<Member>,
}

/// A member of a dictionary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub ty: Type,
    pub required: bool,
    pub default: Option<Value>,
    /// The definition that its name leads to, or is: `streams#dom-readablestreamreadresult-value`.
    pub link: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Dictionary {
    pub parent: Option<String>,
    pub members: Vec<Field>,
}

/// A callback function: its return type and whether it has [LegacyTreatNonObjectAsNull].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Callback {
    pub returns: Type,
    pub extended: Vec<Extended>,
}

/// What a name in a block of IDL is, where it is declared.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Said {
    /// An interface, a mixin, a namespace, a callback, a typedef or an enumeration.
    Interface(String),
    Dictionary(String),
    /// An attribute.
    Field(String),
    /// A member of a dictionary.
    Entry(String),
    /// A value of an enumeration.
    Value(String),
    Constant(Value),
}

/// Everything that some pages declare.
#[derive(Clone, Debug, Default)]
pub struct Idl {
    /// The definitions that the blocks have themselves, by their addresses.
    pub said: BTreeMap<String, Said>,
    interfaces: BTreeMap<String, Interface>,
    mixins: BTreeMap<String, Interface>,
    partials: BTreeMap<String, Vec<Interface>>,
    includes: BTreeMap<String, Vec<String>>,
    pub callback_interfaces: BTreeMap<String, Interface>,
    pub namespaces: BTreeMap<String, Interface>,
    pub dictionaries: BTreeMap<String, Dictionary>,
    pub enumerations: BTreeMap<String, Vec<String>>,
    pub typedefs: BTreeMap<String, Type>,
    pub callbacks: BTreeMap<String, Callback>,
    /// Whether something is in the syntax of its time, which Web IDL has no more: `in float x`, `raises (DOMException)`, several parents, `void`, `[Constructor]`, `implements`.
    pub is_old: bool,
}

impl Idl {
    /// Add some IDL.
    pub fn read_text(&mut self, block: &str) -> Result<()> {
        let mut parser = Parser { tokens: tokens(block)?, at: 0, is_old: false, others: vec![] };
        while parser.at < parser.tokens.len() {
            let start = parser.at;
            parser.definition(self).with_context(|| {
                let near: Vec<&str> =
                    parser.tokens[start..].iter().take(12).map(|t| t.text.as_str()).collect();
                format!("in the IDL `{} …`", near.join(" "))
            })?;
        }
        self.is_old |= parser.is_old;
        Ok(())
    }

    /// The interfaces of old blocks that something is done of, with these members only: each is one of a window's, as all were then. One that is the second parent of another is a mixin,
    /// also where it stands first, and whoever has it has its parents too: `SVGGElement : SVGElement, SVGTransformable`, and `SVGTransformable : SVGLocatable`.
    pub fn of_its_time(mut self, has_steps: impl Fn(&str, &str) -> bool) -> Idl {
        let mixins: std::collections::BTreeSet<String> = self.includes.values().flatten().cloned().collect();
        for (name, one) in &mut self.interfaces {
            if one.parent.as_ref().is_some_and(|parent| mixins.contains(parent) || mixins.contains(name)) {
                let parent = one.parent.take().expect("it is there");
                add(self.includes.entry(name.clone()).or_default(), parent);
            }
        }
        let includes = self.includes.keys().map(|name| (name.clone(), self.all_mixins_of(name))).collect();
        let mut out = Idl { said: self.said, dictionaries: self.dictionaries, includes, ..Idl::default() };
        for (name, mut one) in self.interfaces {
            let is_done = |member: &Member| match member.kind {
                MemberKind::Constructor { .. } => has_steps(&name, "constructor"),
                _ => has_steps(&name, member.name()),
            };
            one.members.retain(is_done);
            if one.members.is_empty() {
                continue;
            }
            if !one.extended.iter().any(|extended| extended.name == "Exposed") {
                let values = vec!["Window".to_string()];
                one.extended.push(Extended { name: "Exposed".to_string(), values, arguments: vec![] });
            }
            match mixins.contains(&name) {
                true => out.mixins.insert(name, one),
                false => out.interfaces.insert(name, one),
            };
        }
        if out.interfaces.is_empty() && out.mixins.is_empty() {
            out.dictionaries.clear();
        }
        out
    }

    /// The mixins that an interface includes, and those that these include.
    fn all_mixins_of(&self, name: &str) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        let mut open = vec![name.to_string()];
        while let Some(one) = open.pop() {
            for mixin in self.mixins_of(&one) {
                if !out.iter().any(|known| known == mixin) {
                    out.push(mixin.to_string());
                    open.push(mixin.to_string());
                }
            }
        }
        out
    }

    /// Add what `of_its_time` gave. An interface that is there gets the members that it has not. One with the name that a newer text gives another as an alias takes the name back: Geometry has
    /// `[LegacyWindowAlias=SVGPoint] interface DOMPoint`, and SVG 2 says that no browser has it so.
    pub fn add_old(&mut self, mut old: Idl) {
        for one in self.interfaces.values_mut() {
            for extended in one.extended.iter_mut().filter(|extended| extended.name == "LegacyWindowAlias") {
                extended.values.retain(|alias| !old.interfaces.contains_key(alias));
            }
            one.extended
                .retain(|extended| extended.name != "LegacyWindowAlias" || !extended.values.is_empty());
        }
        let is_there = |name: &String, idl: &Idl| idl.mixins.contains_key(name);
        let includes = std::mem::take(&mut old.includes);
        for (name, mut mixins) in includes {
            mixins.retain(|mixin| {
                old.mixins.contains_key(mixin)
                    || (old.interfaces.contains_key(&name) && is_there(mixin, self))
            });
            if !mixins.is_empty()
                && (old.interfaces.contains_key(&name) || self.interfaces.contains_key(&name))
            {
                old.includes.insert(name, mixins);
            }
        }
        for (name, mut one) in std::mem::take(&mut old.interfaces) {
            if !self.interfaces.contains_key(&name) {
                self.interfaces.entry(name).or_insert(one);
                continue;
            }
            let has: Vec<String> = self.members_of(&name).map(|member| member.name().to_string()).collect();
            one.members.retain(|member| !has.iter().any(|known| known == member.name()));
            if !one.members.is_empty() {
                self.partials.entry(name).or_default().push(one);
            }
        }
        self.add(old);
    }

    /// Add the IDL of another standard. What is declared here already stays as it is, because the standard itself says it;
    /// what the other one adds to it is added.
    pub fn add_text(&mut self, block: &str) -> Result<()> {
        self.add(Idl::of(block)?);
        Ok(())
    }

    /// What a block declares by itself.
    pub fn of(block: &str) -> Result<Idl> {
        let mut own = Idl::default();
        own.read_text(block)?;
        Ok(own)
    }

    /// Add what other blocks declare.
    pub fn add(&mut self, mut other: Idl) {
        fn missing<T>(from: BTreeMap<String, T>, to: &mut BTreeMap<String, T>) {
            from.into_iter().for_each(|(name, one)| {
                to.entry(name).or_insert(one);
            });
        }
        for (name, dictionary) in std::mem::take(&mut other.dictionaries) {
            let one = self.dictionaries.entry(name).or_default();
            one.parent = one.parent.take().or(dictionary.parent);
            dictionary.members.into_iter().for_each(|member| add(&mut one.members, member));
        }
        for (name, namespace) in std::mem::take(&mut other.namespaces) {
            let one = self.namespaces.entry(name.clone()).or_default();
            one.name = name;
            namespace.members.into_iter().for_each(|member| add(&mut one.members, member));
            namespace.extended.into_iter().for_each(|e| add(&mut one.extended, e));
        }
        missing(other.said, &mut self.said);
        missing(other.interfaces, &mut self.interfaces);
        missing(other.mixins, &mut self.mixins);
        missing(other.enumerations, &mut self.enumerations);
        missing(other.typedefs, &mut self.typedefs);
        missing(other.callbacks, &mut self.callbacks);
        missing(other.callback_interfaces, &mut self.callback_interfaces);
        for (name, parts) in other.partials {
            parts.into_iter().for_each(|part| add(self.partials.entry(name.clone()).or_default(), part));
        }
        for (name, mixins) in other.includes {
            mixins.into_iter().for_each(|mixin| add(self.includes.entry(name.clone()).or_default(), mixin));
        }
    }

    /// The names of everything that has members.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        let all = [&self.interfaces, &self.mixins, &self.namespaces, &self.callback_interfaces];
        all.into_iter().flat_map(|map| map.keys().map(String::as_str))
    }

    /// The members that are declared for an interface, a mixin or a namespace itself, in all of its definitions.
    pub fn members_of(&self, name: &str) -> impl Iterator<Item = &Member> {
        let whole = [&self.interfaces, &self.mixins, &self.namespaces, &self.callback_interfaces];
        let whole = whole.into_iter().filter_map(|map| map.get(name)).collect::<Vec<_>>();
        whole.into_iter().chain(self.partials.get(name).into_iter().flatten()).flat_map(|one| &one.members)
    }

    /// Every member that is declared.
    pub fn members(&self) -> impl Iterator<Item = &Member> {
        let whole = [&self.interfaces, &self.mixins, &self.namespaces, &self.callback_interfaces];
        let whole = whole.into_iter().flat_map(BTreeMap::values);
        whole.chain(self.partials.values().flatten()).flat_map(|one| &one.members)
    }

    /// The names of the interfaces, mixins and namespaces whose member leads to the same definition as this one, but for its own: “The ⟦`x`⟧ attribute”
    /// is defined once for `DOMPointReadOnly` and `DOMPoint` (Geometry §2), and its steps are those of both. In alphabetical order.
    pub fn also<'a>(&'a self, member: &'a Member) -> Vec<&'a str> {
        let is_one = |other: &&Member| {
            other.link == member.link
                && other.name() == member.name()
                && other.is_static == member.is_static
                && other.of != member.of
        };
        let found: std::collections::BTreeSet<&str> = match member.link.is_empty() {
            true => Default::default(),
            false => self.members().filter(is_one).map(|other| other.of.as_str()).collect(),
        };
        found.into_iter().collect()
    }

    /// The names of the interfaces, in alphabetical order.
    pub fn interfaces(&self) -> impl Iterator<Item = &Interface> {
        self.interfaces.values()
    }

    /// The names of what an object can be, each with the interface, mixin or callback interface that it names. An interface can have more than one:
    /// `[LegacyWindowAlias=SVGPoint] interface DOMPoint` (Web IDL §3.4.8).
    pub fn names_of_interfaces(&self) -> impl Iterator<Item = (&str, &str)> {
        let all = [&self.interfaces, &self.mixins, &self.callback_interfaces];
        let own = all.into_iter().flat_map(|map| map.keys().map(|name| (name.as_str(), name.as_str())));
        let others = self.interfaces.values().flat_map(|one| {
            let aliases = one.extended.iter().filter(|extended| extended.name == "LegacyWindowAlias");
            aliases.flat_map(|extended| &extended.values).map(|alias| (alias.as_str(), one.name.as_str()))
        });
        own.chain(others)
    }

    /// The mixins that an interface includes.
    pub fn mixins_of(&self, name: &str) -> impl Iterator<Item = &str> {
        self.includes.get(name).into_iter().flatten().map(String::as_str)
    }
}

/// Add a part once: a page repeats all of its IDL in an index at its end.
fn add<T: PartialEq>(parts: &mut Vec<T>, part: T) {
    if !parts.contains(&part) {
        parts.push(part);
    }
}

/// The IDL of a page, by block.
pub fn blocks(page: &Element) -> Vec<String> {
    let mut out = Vec::new();
    blocks_of(page, &mut out);
    out
}

/// A block whose links to its own text have the name of that text: `dom#dom-node-appendchild`.
pub fn in_text(block: &str, name: &str) -> String {
    block.replace(&format!("{LINK}#"), &format!("{LINK}{name}#"))
}

/// The text of the IDL blocks in an element: `<pre class="… idl …">`, and `<pre><code class="idl">`. An example
/// declares nothing, and neither does the block that HTML shows its typographic conventions with (`extract`).
fn blocks_of(element: &Element, out: &mut Vec<String>) {
    let is_block =
        |e: &Element| e.has_class("idl") && (e.name == "pre" || e.name == "code" && element.name == "pre");
    for node in &element.children {
        if let Node::Element(inner) = node
            && !inner.has_class("example")
            && !inner.has_class("extract")
        {
            match is_block(inner) {
                true => out.push(text_of(inner)),
                false => blocks_of(inner, out),
            }
        }
    }
}

/// Around the address of a link, in front of the words that it is on.
const LINK: char = '\u{1}';

pub fn text_of(element: &Element) -> String {
    let part = |node: &Node| match node {
        Node::Text(text) => text.words.clone(),
        // ReSpec puts a heading into the block.
        Node::Element(element) if element.has_class("idlHeader") => String::new(),
        Node::Element(element) => {
            let link = match element.name.as_str() {
                "a" => element.attribute("href").to_string(),
                "dfn" if !element.attribute("id").is_empty() => format!("#{}", element.attribute("id")),
                _ => String::new(),
            };
            let mark = if link.is_empty() || link.contains(LINK) {
                String::new()
            } else {
                format!("{LINK}{link}{LINK}")
            };
            format!("{mark}{}", text_of(element))
        }
    };
    element.children.iter().map(part).collect()
}

/// A token, and whether it is a string.
#[derive(Clone, Debug)]
struct Token {
    text: String,
    string: bool,
    /// Where the words lead.
    link: String,
}

fn tokens(text: &str) -> Result<Vec<Token>> {
    let mut out = Vec::new();
    let mut rest = text.trim_start();
    let mut link = String::new();
    while let Some(first) = rest.chars().next() {
        if first == LINK {
            let (address, more) = rest[1..].split_once(LINK).context("a link without its end")?;
            (link, rest) = (address.to_string(), more.trim_start());
            continue;
        }
        let numeric = first.is_ascii_digit() || first == '-' || first == '.';
        let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '-' || numeric && c == '.';
        let end = if let Some(comment) = rest.strip_prefix("//") {
            rest = comment.split_once('\n').map_or("", |(_, more)| more).trim_start();
            continue;
        } else if let Some(comment) = rest.strip_prefix("/*") {
            rest = comment.split_once("*/").context("a comment without its end")?.1.trim_start();
            continue;
        } else if first == '"' {
            let end = rest[1..].find('"').context("a string without its end")?;
            out.push(Token {
                text: rest[1..=end].replace(LINK, ""),
                string: true,
                link: std::mem::take(&mut link),
            });
            rest = rest[end + 2..].trim_start();
            continue;
        } else if rest.starts_with("...") {
            3
        } else if word(first) {
            rest.find(|c: char| !word(c)).unwrap_or(rest.len())
        } else {
            first.len_utf8()
        };
        out.push(Token { text: rest[..end].to_string(), string: false, link: std::mem::take(&mut link) });
        rest = rest[end..].trim_start();
    }
    Ok(out)
}

struct Parser {
    tokens: Vec<Token>,
    at: usize,
    is_old: bool,
    /// The parents of an interface behind its first, `interface SVGSVGElement : SVGElement, SVGTests, SVGZoomAndPan`: what is a mixin today.
    others: Vec<String>,
}

impl Parser {
    fn peek(&self) -> &str {
        self.tokens.get(self.at).filter(|t| !t.string).map_or("", |t| &t.text)
    }

    fn is(&self, text: &str) -> bool {
        self.peek() == text
    }

    fn take(&mut self, text: &str) -> bool {
        let found = self.is(text);
        self.at += usize::from(found);
        found
    }

    /// A word that only old blocks have.
    fn old(&mut self, text: &str) -> bool {
        let found = self.take(text);
        self.is_old |= found;
        found
    }

    /// `raises (A, B)`: an old block names what a member throws, and what `set` or `get` of an attribute does.
    fn raised(&mut self) -> Result<()> {
        while self.old("raises") || self.old("setraises") || self.old("getraises") {
            self.expect("(")?;
            while !self.take(")") {
                self.identifier()?;
                self.take(",");
            }
        }
        Ok(())
    }

    fn expect(&mut self, text: &str) -> Result<()> {
        ensure!(self.take(text), "expected `{text}`, found `{}`", self.peek());
        Ok(())
    }

    fn next(&mut self) -> Result<Token> {
        let token = self.tokens.get(self.at).context("the block ends here")?.clone();
        self.at += 1;
        Ok(token)
    }

    /// An identifier; a leading `_` only keeps it apart from keywords (Web IDL §2.1).
    fn identifier(&mut self) -> Result<String> {
        let token = self.next()?;
        let good = !token.string && token.text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
        ensure!(good, "expected an identifier, found `{}`", token.text);
        Ok(token.text.strip_prefix('_').unwrap_or(&token.text).to_string())
    }

    /// The name of what is declared here, and where it is defined.
    fn declared(&mut self, idl: &mut Idl, said: impl Fn(String) -> Said) -> Result<String> {
        let link = self.tokens.get(self.at).map(|token| token.link.clone()).unwrap_or_default();
        let name = self.identifier()?;
        if !link.is_empty() {
            idl.said.entry(link).or_insert_with(|| said(name.clone()));
        }
        Ok(name)
    }

    fn extended(&mut self) -> Result<Vec<Extended>> {
        let mut out = Vec::new();
        if !self.take("[") {
            return Ok(out);
        }
        loop {
            let mut one = Extended { name: self.identifier()?, values: vec![], arguments: vec![] };
            if let Some((_, today)) = RENAMED.iter().find(|(then, _)| *then == one.name) {
                (one.name, self.is_old) = (today.to_string(), true);
            }
            self.is_old |= one.name == "Constructor";
            ensure!(
                KNOWN.contains(&one.name.as_str()) || one.name == "Constructor",
                "[{}] is an extended attribute that is not known",
                one.name
            );
            if self.take("=") {
                if self.take("(") {
                    while !self.take(")") {
                        one.values.push(self.next()?.text);
                        self.take(",");
                    }
                } else {
                    one.values.push(self.next()?.text);
                }
            }
            if self.is("(") {
                one.arguments = self.arguments()?;
            }
            out.push(one);
            if !self.take(",") {
                self.expect("]")?;
                return Ok(out);
            }
        }
    }

    fn ty(&mut self) -> Result<Type> {
        let extended = self.extended()?;
        let kind = if self.take("(") {
            let mut members = vec![self.ty()?];
            while self.take("or") {
                members.push(self.ty()?);
            }
            self.expect(")")?;
            Kind::Union(members)
        } else {
            self.single_type()?
        };
        let ty = Type { kind, extended };
        Ok(match self.take("?") {
            true => Type { kind: Kind::Nullable(Box::new(ty)), extended: vec![] },
            false => ty,
        })
    }

    fn single_type(&mut self) -> Result<Kind> {
        let word = self.identifier()?;
        let unsigned = word == "unsigned";
        let unrestricted = word == "unrestricted";
        let word = if unsigned || unrestricted { self.identifier()? } else { word };
        Ok(match word.as_str() {
            "any" | "undefined" | "boolean" | "object" | "symbol" | "bigint" | "DOMString" | "USVString"
            | "ByteString" => Kind::Plain(word),
            "byte" => Kind::Integer(8, true),
            "octet" => Kind::Integer(8, false),
            "short" => Kind::Integer(16, !unsigned),
            "long" if self.take("long") => Kind::Integer(64, !unsigned),
            "long" => Kind::Integer(32, !unsigned),
            "void" => {
                self.is_old = true;
                Kind::Plain("undefined".to_string())
            }
            "float" => Kind::Float(unrestricted, true),
            "double" => Kind::Float(unrestricted, false),
            "sequence" | "async_sequence" | "Promise" | "record" | "FrozenArray" | "ObservableArray" => {
                self.expect("<")?;
                let mut of = vec![self.ty()?];
                while self.take(",") {
                    of.push(self.ty()?);
                }
                self.expect(">")?;
                Kind::Of(word, of)
            }
            _ => Kind::Named(word),
        })
    }

    fn value(&mut self) -> Result<Value> {
        let token = self.next()?;
        if token.string {
            return Ok(Value::Text(token.text));
        }
        Ok(match token.text.as_str() {
            "null" => Value::Null,
            "undefined" => Value::Undefined,
            "true" => Value::Bool(true),
            "false" => Value::Bool(false),
            "[" => {
                self.expect("]")?;
                Value::List
            }
            "{" => {
                self.expect("}")?;
                Value::Dictionary
            }
            number => {
                let digits = number.trim_start_matches('-');
                let is_number =
                    digits.starts_with(|c: char| c.is_ascii_digit()) || matches!(digits, "Infinity" | "NaN");
                ensure!(is_number, "expected a value, found `{number}`");
                Value::Number(number.to_string())
            }
        })
    }

    fn arguments(&mut self) -> Result<Vec<Argument>> {
        self.expect("(")?;
        let mut out = Vec::new();
        while !self.take(")") {
            let extended = self.extended()?;
            self.old("in");
            let optional = self.take("optional");
            let mut ty = self.ty()?;
            ty.extended.extend(extended);
            let variadic = self.take("...");
            let name = self.identifier()?;
            let default = if self.take("=") { Some(self.value()?) } else { None };
            out.push(Argument { name, ty, optional, variadic, default });
            self.take(",");
        }
        Ok(out)
    }

    /// `: Name`, if it is there.
    fn parent(&mut self) -> Result<Option<String>> {
        if !self.take(":") {
            return Ok(None);
        }
        let first = self.identifier()?;
        while self.old(",") {
            let other = self.identifier()?;
            self.others.push(other);
        }
        Ok(Some(first))
    }

    fn definition(&mut self, idl: &mut Idl) -> Result<()> {
        let extended = self.extended()?;
        let partial = self.take("partial");
        match self.identifier()?.as_str() {
            "interface" => {
                let mixin = self.take("mixin");
                let name = self.declared(idl, Said::Interface)?;
                let parent = self.parent()?;
                for other in std::mem::take(&mut self.others) {
                    add(idl.includes.entry(name.clone()).or_default(), other);
                }
                let mut members = self.members(idl, &name)?;
                let (constructors, extended): (Vec<_>, Vec<_>) =
                    extended.into_iter().partition(|one| one.name == "Constructor");
                members.extend(constructors.into_iter().map(|one| Member {
                    kind: MemberKind::Constructor { arguments: one.arguments },
                    extended: vec![],
                    is_static: false,
                    of: name.clone(),
                    link: String::new(),
                }));
                let one = Interface { name: name.clone(), parent, extended, members };
                match (partial, mixin) {
                    (true, _) => add(idl.partials.entry(name).or_default(), one),
                    (false, true) => drop(idl.mixins.insert(name, one)),
                    (false, false) => drop(idl.interfaces.insert(name, one)),
                }
            }
            "namespace" => {
                let name = self.declared(idl, Said::Interface)?;
                let members = self.members(idl, &name)?;
                let one = idl.namespaces.entry(name.clone()).or_default();
                one.name = name;
                members.into_iter().for_each(|member| add(&mut one.members, member));
                extended.into_iter().for_each(|e| add(&mut one.extended, e));
            }
            "dictionary" => {
                let name = self.declared(idl, Said::Dictionary)?;
                let parent = self.parent()?;
                let own = name.clone();
                let one = idl.dictionaries.entry(name).or_default();
                one.parent = one.parent.take().or(parent);
                self.expect("{")?;
                while !self.take("}") {
                    let extended = self.extended()?;
                    let required = self.take("required");
                    let mut ty = self.ty()?;
                    ty.extended.extend(extended);
                    let link = self.tokens.get(self.at).map(|token| token.link.clone()).unwrap_or_default();
                    let name = self.declared(idl, Said::Entry)?;
                    let default = if self.take("=") { Some(self.value()?) } else { None };
                    self.expect(";")?;
                    let one = idl.dictionaries.get_mut(&own).expect("it is there");
                    add(&mut one.members, Field { name, ty, required, default, link });
                }
            }
            "enum" => {
                let name = self.declared(idl, Said::Interface)?;
                self.expect("{")?;
                let mut values = Vec::new();
                while !self.take("}") {
                    let value = self.next()?;
                    if !value.link.is_empty() {
                        idl.said.entry(value.link).or_insert_with(|| Said::Value(value.text.clone()));
                    }
                    values.push(value.text);
                    self.take(",");
                }
                idl.enumerations.insert(name, values);
            }
            "typedef" => {
                let ty = self.ty()?;
                let name = self.declared(idl, Said::Interface)?;
                idl.typedefs.insert(name, ty);
            }
            "callback" => {
                if self.take("interface") {
                    let name = self.declared(idl, Said::Interface)?;
                    let members = self.members(idl, &name)?;
                    let one = Interface { name: name.clone(), parent: None, extended, members };
                    idl.callback_interfaces.insert(name, one);
                } else {
                    self.take("constructor");
                    let name = self.declared(idl, Said::Interface)?;
                    self.expect("=")?;
                    let returns = self.ty()?;
                    self.arguments()?;
                    idl.callbacks.insert(name, Callback { returns, extended });
                }
            }
            name => {
                if !self.old("implements") {
                    self.expect("includes")?;
                }
                add(idl.includes.entry(name.to_string()).or_default(), self.identifier()?);
            }
        }
        self.take(";");
        Ok(())
    }

    fn members(&mut self, idl: &mut Idl, of: &str) -> Result<Vec<Member>> {
        self.expect("{")?;
        let mut out = Vec::new();
        while !self.take("}") {
            let member = self.member(of).with_context(|| format!("in `{of}`"))?;
            let said = match &member.kind {
                MemberKind::Constant { value, .. } => Some(Said::Constant(value.clone())),
                MemberKind::Attribute { name, .. } => Some(Said::Field(name.clone())),
                _ => None,
            };
            if let Some(said) = said.filter(|_| !member.link.is_empty()) {
                idl.said.entry(member.link.clone()).or_insert(said);
            }
            out.push(member);
        }
        Ok(out)
    }

    fn member(&mut self, of: &str) -> Result<Member> {
        let mut extended = self.extended()?;
        let start = self.at;
        let is_static = self.take("static");
        let mut special = None;
        for word in ["getter", "setter", "deleter", "stringifier"] {
            if self.take(word) {
                special = Some(word.to_string());
            }
        }
        self.take("inherit");
        let kind = if special.as_deref() == Some("stringifier") && self.is(";") {
            MemberKind::Stringifier
        } else if self.take("const") {
            let ty = self.ty()?;
            let name = self.identifier()?;
            self.expect("=")?;
            MemberKind::Constant { name, ty, value: self.value()? }
        } else if self.is("constructor") {
            self.at += 1;
            MemberKind::Constructor { arguments: self.arguments()? }
        } else if matches!(self.peek(), "readonly" | "attribute") {
            let read_only = self.take("readonly");
            if matches!(self.peek(), "maplike" | "setlike") {
                self.collection()?
            } else {
                self.expect("attribute")?;
                let mut ty = self.ty()?;
                // What applies to types applies to the attribute's (Web IDL §2.13.33).
                let to_types = ["LegacyNullToEmptyString", "Clamp", "EnforceRange"];
                ty.extended.extend(extended.iter().filter(|e| to_types.contains(&e.name.as_str())).cloned());
                extended.retain(|e| !to_types.contains(&e.name.as_str()));
                MemberKind::Attribute { name: self.identifier()?, ty, read_only }
            }
        } else if matches!(self.peek(), "iterable" | "async_iterable" | "maplike" | "setlike") {
            self.collection()?
        } else {
            let returns = self.ty()?;
            let name = if self.is("(") { String::new() } else { self.identifier()? };
            // SVG Paths has `DOMString type;` in an interface.
            if self.is(";") {
                self.is_old = true;
                MemberKind::Attribute { name, ty: returns, read_only: false }
            } else {
                MemberKind::Operation { name, returns, arguments: self.arguments()?, special }
            }
        };
        self.raised()?;
        let mut member = Member { kind, extended, is_static, of: of.to_string(), link: String::new() };
        // The first token with the member's name is that name: an argument's comes after it, and a type is no member.
        let name = match &member.kind {
            MemberKind::Constructor { .. } => "constructor",
            _ => member.name(),
        };
        let own =
            self.tokens[start..self.at].iter().find(|t| !t.string && t.text.trim_start_matches('_') == name);
        member.link = own.map_or_else(String::new, |token| token.link.clone());
        self.expect(";")?;
        Ok(member)
    }

    fn collection(&mut self) -> Result<MemberKind> {
        let mut kind = self.identifier()?;
        let mut depth = 0;
        loop {
            match self.peek() {
                "<" | "(" => depth += 1,
                // “If two type parameters are given, then the interface has a pair iterator” (Web IDL §2.5.9).
                "," if depth == 1 && matches!(kind.as_str(), "iterable" | "async_iterable") => {
                    kind = format!("pair {kind}");
                }
                ">" | ")" => depth -= 1,
                ";" if depth == 0 => return Ok(MemberKind::Collection(kind)),
                "" => bail!("the block ends in `{kind}`"),
                _ => {}
            }
            self.at += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(text: &str) -> Idl {
        let mut idl = Idl::default();
        let page =
            crate::whatwg::page(&format!("<pre class=\"def idl\">{text}</pre>")).expect("the page reads");
        blocks(&page).iter().for_each(|block| idl.read_text(block).expect("the IDL reads"));
        idl
    }

    /// spec 020 FR16: an extended attribute that is not known is an error: what a page sees of it would be missing without
    /// a word.
    #[test]
    fn unknown_extended_attributes_are_refused() {
        let error = Idl::default()
            .read_text("interface A { [Sticky] attribute long a; };")
            .expect_err("it is unknown");
        assert!(format!("{error:#}").contains("[Sticky]"), "{error:#}");
        Idl::default()
            .read_text("interface A { [PutForwards=b] readonly attribute A a; };")
            .expect("it reads");
    }

    /// spec 020 FR16: what another standard's extract says adds to a declaration, and never replaces it.
    #[test]
    fn extracts_only_add() {
        let mut idl = read("interface A { attribute long a; }; dictionary D { long d; }; typedef long T;");
        let more = "interface A { attribute long b; }; partial interface A { attribute long c; }; \
                    partial dictionary D { long e; }; typedef DOMString T; interface B {};";
        idl.add_text(more).expect("it reads");
        let names =
            |idl: &Idl| -> Vec<String> { idl.members_of("A").map(|m| m.name().to_string()).collect() };
        assert_eq!(names(&idl), ["a", "c"]);
        assert_eq!(
            idl.dictionaries["D"].members.iter().map(|m| m.name.as_str()).collect::<Vec<_>>(),
            ["d", "e"]
        );
        assert!(
            matches!(idl.typedefs["T"].kind, Kind::Integer(32, true)) && idl.interfaces.contains_key("B")
        );
    }

    /// spec 020 FR2: a block in the syntax of its time is read: what a member throws, `in`, several parents, `void`, `[Constructor]`, `implements`. What has steps is there, what a newer text
    /// says of an interface stays, and one that another implements is its mixin.
    #[test]
    fn old_blocks_are_read() {
        let old = Idl::of(
            "interface Old : Base, Other { attribute float x setraises(DOMException); void turn(in float angle) raises(A, B); };\
             [NoInterfaceObject] interface Part { DOMString type; }; New implements Part; [Constructor(long a)] interface New { attribute long b; attribute long c; };",
        );
        let old = old.expect("it reads");
        assert!(old.is_old && !Idl::of("interface A { undefined b(long c); };").expect("it reads").is_old);
        assert_eq!(
            (old.interfaces["Old"].parent.as_deref(), old.all_mixins_of("Old")),
            (Some("Base"), vec!["Other".to_string()])
        );
        assert!(
            matches!(&old.interfaces["Old"].members[1].kind, MemberKind::Operation { returns, arguments, .. }
            if returns.kind == Kind::Plain("undefined".to_string()) && arguments[0].name == "angle")
        );
        let done = ["Old.turn", "Part.type", "New.constructor", "New.b", "New.c"];
        let old =
            old.of_its_time(|interface, member| done.contains(&format!("{interface}.{member}").as_str()));
        assert_eq!(old.interfaces["Old"].members.len(), 1);
        let mut all = Idl::of("[Exposed=Window] interface New { attribute long b; }; [LegacyWindowAlias=(Old,Older), Exposed=Window] interface Newer { };").expect("it reads");
        all.add_old(old);
        let names =
            |name: &str| all.members_of(name).map(|member| member.name().to_string()).collect::<Vec<_>>();
        assert_eq!(
            (names("New"), names("Old"), names("Part")),
            (
                vec!["b".to_string(), "c".to_string(), String::new()],
                vec!["turn".to_string()],
                vec!["type".to_string()]
            )
        );
        assert_eq!(all.mixins_of("New").collect::<Vec<_>>(), ["Part"]);
        assert_eq!(
            all.names_of_interfaces()
                .filter(|(_, of)| *of == "Newer")
                .map(|(name, _)| name)
                .collect::<Vec<_>>(),
            ["Newer", "Older"]
        );
        for wrong in ["interface A { void b() raises; };", "interface A { attribute long b throws(C); };"] {
            assert!(Idl::of(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 020 FR2: an interface has the members of its definition and of its partial ones, and names its mixins.
    #[test]
    fn an_interface_has_the_members_of_its_parts() {
        let idl = read(
            "[Exposed=Window] interface Node : EventTarget { const unsigned short A = 1; // a comment\n \
             readonly attribute Node? parent; };\n\
             interface mixin More { undefined add((Node or DOMString)... nodes); };\n\
             Node includes More;\n\
             [Exposed=Worker] partial interface Node { Node clone(optional boolean deep = false); };",
        );
        assert_eq!(idl.interfaces["Node"].parent.as_deref(), Some("EventTarget"));
        let names: Vec<&str> = idl.members_of("Node").map(Member::name).collect();
        assert_eq!(names, ["A", "parent", "clone"]);
        assert_eq!(idl.mixins_of("Node").collect::<Vec<_>>(), ["More"]);
        assert_eq!(idl.members_of("More").map(Member::name).collect::<Vec<_>>(), ["add"]);
    }

    /// spec 020 FR2: the types, the default values and the special members of the grammar.
    #[test]
    fn types_and_members_read() {
        let idl = read(
            "dictionary Init : Base { required unsigned long long size; (DOMString or sequence&lt;long>)? of = null; };\n\
             enum Mode { \"open\", \"closed\" };\n\
             typedef (Request or USVString) RequestInfo;\n\
             [LegacyTreatNonObjectAsNull] callback Handler = any (Event event);\n\
             interface Map { iterable&lt;DOMString, any>; readonly setlike&lt;DOMString>; stringifier; \
             getter DOMString item(unsigned long index); static Map of(any... values); };",
        );
        let init = &idl.dictionaries["Init"];
        assert_eq!(init.members[0].ty.kind, Kind::Integer(64, false));
        assert!(init.members[0].required);
        assert_eq!(init.members[1].default, Some(Value::Null));
        assert_eq!(idl.enumerations["Mode"], ["open", "closed"]);
        assert!(matches!(&idl.typedefs["RequestInfo"].kind, Kind::Union(members) if members.len() == 2));
        assert_eq!(idl.callbacks["Handler"].returns.kind, Kind::Plain("any".into()));
        let map = &idl.interfaces["Map"];
        assert_eq!(map.members[0].kind, MemberKind::Collection("pair iterable".into()));
        assert_eq!(map.members[1].kind, MemberKind::Collection("setlike".into()));
        assert_eq!(map.members[2].kind, MemberKind::Stringifier);
        assert!(map.members[4].is_static);
    }

    /// spec 020 FR1, FR2: an interface can have other names on `Window` (Web IDL §3.4.8), and one definition can be that of the same member of several
    /// interfaces: “The ⟦`x`⟧ attribute” of `DOMPointReadOnly` and `DOMPoint` (Geometry §2).
    #[test]
    fn names_and_definitions_that_interfaces_share_are_known() {
        let idl = read(
            "interface Fixed { readonly attribute double <a href=#x>x</a>; static Fixed <a href=#of>of</a>(); };\n\
             [LegacyWindowAlias=(OldPoint,Older)] interface Point : Fixed { attribute double <a href=#x>x</a>; attribute double <a href=#x>y</a>; \
             Point <a href=#of>of</a>(); };\n\
             interface Other { attribute double x; }; interface mixin More {}; callback interface Back { undefined go(); };",
        );
        let names: BTreeMap<&str, &str> = idl.names_of_interfaces().collect();
        assert_eq!((names["Point"], names["OldPoint"], names["Older"]), ("Point", "Point", "Point"));
        assert_eq!((names["More"], names["Back"], names.len()), ("More", "Back", 7));
        let of = |name: &str| {
            idl.members_of(name).map(|member| (member.name(), idl.also(member))).collect::<Vec<_>>()
        };
        // What one of them has as a static member is another thing, and so is a member with another name.
        assert_eq!(of("Fixed"), [("x", vec!["Point"]), ("of", vec![])]);
        assert_eq!(of("Point"), [("x", vec!["Fixed"]), ("y", vec![]), ("of", vec![])]);
        assert_eq!(of("Other"), [("x", vec![])]);
    }
}
