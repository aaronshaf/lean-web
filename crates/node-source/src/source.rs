//! What the files of the source declare: classes, functions, variables, enums and other names for types, by their whole names.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use anyhow::{Result, bail, ensure};

use crate::ast::*;
use crate::parse::{BUILT_IN, Parser, split_angles};
use crate::token::{Place, Tok, Token};

/// Another name for a type or for something else.
#[derive(Clone, Debug)]
pub struct Alias {
    pub scope: String,
    pub template: Vec<TemplateParam>,
    pub ty: Type,
    pub is_local: bool,
    pub place: Place,
}

/// `using A::B`, or `using namespace A` when it has no name of its own.
#[derive(Clone, Debug)]
pub struct Using {
    pub target: Name,
    pub is_namespace: bool,
    pub place: Place,
}

/// A macro that stays, used among declarations.
#[derive(Clone, Debug)]
pub struct Invocation {
    pub name: String,
    pub args: Vec<Expr>,
    pub scope: String,
    pub place: Place,
}

/// Everything that is declared.
#[derive(Default)]
pub struct Source {
    pub classes: BTreeMap<String, Vec<Rc<Class>>>,
    pub functions: BTreeMap<String, Vec<Rc<Function>>>,
    pub variables: BTreeMap<String, Vec<Rc<Variable>>>,
    pub enums: BTreeMap<String, Vec<Rc<Enum>>>,
    pub aliases: BTreeMap<String, Vec<Rc<Alias>>>,
    /// The `using`s by the scope that they stand in.
    pub usings: HashMap<String, Vec<Using>>,
    /// Each constant of an enum by its whole name: `E::kX`, and `kX` beside the enum when its names are there too.
    pub enum_values: HashMap<String, (Rc<Enum>, usize)>,
    /// The files that are compiled for themselves. What a `using` says there counts nowhere else.
    pub mains: BTreeSet<u32>,
    pub invocations: Vec<Invocation>,
    pub namespaces: BTreeSet<String>,
    /// The names that are types somewhere.
    pub types: BTreeSet<Rc<str>>,
    /// What could not be read, with why.
    pub unread: Vec<(Place, String)>,
    /// What has been read already: a header is read with every file that includes it.
    seen: HashSet<(Place, String)>,
    /// How many names without one have been made.
    unnamed: usize,
    /// How many questions are being asked that need each other.
    pub asked: Cell<usize>,
}

/// Where a declaration stands.
#[derive(Clone)]
struct Scope {
    name: String,
    /// Whether it is a class.
    is_class: bool,
    is_local: bool,
}

impl Scope {
    fn within(&self, name: &str) -> String {
        if self.name.is_empty() { name.to_string() } else { format!("{}::{name}", self.name) }
    }

    /// The name of the class or the namespace itself, without the arguments of a template.
    fn last(&self) -> &str {
        self.name.split('<').next().unwrap_or("").rsplit("::").next().unwrap_or("")
    }
}

/// The names of types that a text declares, and those that C and C++ have.
fn declared_types(tokens: &[Token], types: &mut BTreeSet<Rc<str>>) {
    for (i, token) in tokens.iter().enumerate() {
        let Some(word) = token.ident() else { continue };
        match &**word {
            "class" | "struct" | "union" | "enum" | "typename" => {
                let mut next = i + 1;
                while tokens
                    .get(next)
                    .is_some_and(|t| t.is("[") || t.is("]") || t.is_ident("nodiscard") || t.is_ident("class"))
                {
                    next += 1;
                }
                if let Some(name) = tokens.get(next).and_then(Token::ident) {
                    types.insert(name.clone());
                }
            }
            "using" if tokens.get(i + 2).is_some_and(|t| t.is("=")) => {
                if let Some(name) = tokens[i + 1].ident() {
                    types.insert(name.clone());
                }
            }
            "typedef" => {
                // The name is the last one before `;`, or that of `(*name)(…)`.
                let mut depth = 0;
                let mut last = None;
                for (j, t) in tokens[i..].iter().enumerate() {
                    depth += i32::from(t.is("{") || t.is("(")) - i32::from(t.is("}") || t.is(")"));
                    if t.is(";") && depth == 0 {
                        break;
                    }
                    let is_pointer = t.is("(") && tokens[i + j + 1..].first().is_some_and(|t| t.is("*"));
                    if is_pointer && depth == 1 {
                        last = tokens.get(i + j + 2).and_then(Token::ident).cloned();
                        break;
                    }
                    if depth == 0 && t.ident().is_some() {
                        last = t.ident().cloned();
                    }
                }
                types.extend(last);
            }
            _ => {}
        }
    }
}

/// The types that come from headers which are not in the source.
const KNOWN: &[&str] = &[
    "size_t",
    "ssize_t",
    "ptrdiff_t",
    "intptr_t",
    "uintptr_t",
    "int8_t",
    "int16_t",
    "int32_t",
    "int64_t",
    "uint8_t",
    "uint16_t",
    "uint32_t",
    "uint64_t",
    "off_t",
    "mode_t",
    "uid_t",
    "gid_t",
    "pid_t",
    "time_t",
    "socklen_t",
    "sockaddr",
    "sockaddr_in",
    "sockaddr_in6",
    "sa_family_t",
    "in_port_t",
    "string",
    "string_view",
    "vector",
    "FILE",
    "va_list",
    "nullptr_t",
];

impl Source {
    /// Reads the declarations of a file, whose tokens these are with all that it includes.
    pub fn add(&mut self, tokens: Vec<Token>) {
        self.mains.extend(tokens.last().map(|t| t.place.file));
        let tokens = Rc::new(split_angles(tokens));
        self.types.extend(KNOWN.iter().map(|t| Rc::from(*t)));
        let mut types = std::mem::take(&mut self.types);
        declared_types(&tokens, &mut types);
        let end = tokens.len();
        let mut parser = Parser::new(&tokens, 0, end, &types);
        let scope = Scope { name: String::new(), is_class: false, is_local: false };
        while parser.at < end {
            let before = parser.at;
            self.items(&mut parser, &scope);
            if parser.at == before {
                parser.at += 1;
            }
        }
        self.types = types;
    }

    /// Whether something is new; it is not when the same file was read before.
    fn is_new(&mut self, place: Place, name: &str) -> bool {
        self.seen.insert((place, name.to_string()))
    }

    /// The declarations up to the `}` that ends them.
    fn items(&mut self, p: &mut Parser, scope: &Scope) {
        while p.peek(0).is_some() && !p.is("}") {
            let (start, place) = (p.at, p.place());
            if let Err(why) = self.item(p, scope, vec![]) {
                if self.is_new(place, "unread") {
                    self.unread.push((place, format!("{why:#}")));
                }
                // On to the next declaration.
                p.at = start;
                loop {
                    if p.is("{") || p.is("(") || p.is("[") {
                        let is_body = p.is("{");
                        if p.skip_group().is_err() || (is_body && !p.is(";") && !p.is(",") && !p.is(")")) {
                            break;
                        }
                        continue;
                    }
                    if p.peek(0).is_none() || p.is("}") {
                        break;
                    }
                    let ends = p.is(";");
                    p.at += 1;
                    if ends {
                        break;
                    }
                }
            }
        }
    }

    fn block_of_items(&mut self, p: &mut Parser, scope: &Scope) -> Result<()> {
        p.needs("{")?;
        self.items(p, scope);
        p.needs("}")
    }

    fn item(&mut self, p: &mut Parser, scope: &Scope, template: Vec<TemplateParam>) -> Result<()> {
        p.skip_attributes()?;
        let place = p.place();
        if p.takes(";") {
            return Ok(());
        }
        let word = p.peek(0).and_then(Token::ident).cloned().unwrap_or_else(|| "".into());
        match &*word {
            "namespace" => return self.namespace(p, scope),
            "inline" if p.peek(1).is_some_and(|t| t.is_ident("namespace")) => {
                p.at += 1;
                return self.namespace(p, scope);
            }
            "extern" if matches!(p.peek(1).map(|t| &t.tok), Some(Tok::Str(..))) => {
                p.at += 2;
                return if p.is("{") { self.block_of_items(p, scope) } else { self.item(p, scope, template) };
            }
            "using" => return self.using(p, scope, template),
            "typedef" => return self.typedef(p, scope),
            "template" => {
                p.at += 1;
                if !p.is("<") {
                    // An instance that is asked for: `template class X<int>;`
                    while !p.takes(";") {
                        ensure!(p.peek(0).is_some(), "a declaration has no end");
                        p.at += 1;
                    }
                    return Ok(());
                }
                let mut params = template;
                params.extend(p.template_params()?);
                return self.item(p, scope, params);
            }
            "static_assert" | "concept" | "friend" => {
                while !p.is(";") {
                    let is_body = p.is("{");
                    if p.is("(") || p.is("{") || p.is("[") {
                        p.skip_group()?;
                        if is_body && !p.is(";") {
                            return Ok(());
                        }
                    } else {
                        ensure!(p.peek(0).is_some(), "a declaration has no end");
                        p.at += 1;
                    }
                }
                p.at += 1;
                return Ok(());
            }
            "public" | "private" | "protected" if p.peek(1).is_some_and(|t| t.is(":")) => {
                p.at += 2;
                return Ok(());
            }
            "class" | "struct" | "union" => {
                if let Some(name) = self.read_class(p, scope, &template)? {
                    return self.variables_of(p, scope, Type::Named(Name::of(&[&name])), false);
                }
            }
            // `static struct { … } x;`
            "static" | "const" | "constexpr" => {
                let start = p.at;
                while ["static", "const", "constexpr", "inline"].iter().any(|w| p.is_word(w)) {
                    p.at += 1;
                }
                if ["class", "struct", "union"].iter().any(|w| p.is_word(w))
                    && let Some(name) = self.read_class(p, scope, &template)?
                {
                    return self.variables_of(p, scope, Type::Named(Name::of(&[&name])), true);
                }
                p.at = start;
            }
            "enum" => {
                if let Some(name) = self.enumeration(p, scope)? {
                    return self.variables_of(p, scope, Type::Named(Name::of(&[&name])), false);
                }
            }
            _ => {}
        }
        // A macro that stays: `NODE_BINDING_CONTEXT_AWARE_INTERNAL(fs, …)`.
        let is_macro = p.peek(1).is_some_and(|t| t.is("("))
            && !word.is_empty()
            && &*word != "decltype"
            && &*word != "alignas"
            && !BUILT_IN.contains(&&*word)
            && !(scope.is_class && &*word == scope.last());
        if is_macro {
            p.at += 1;
            let args = p.call_args()?;
            p.takes(";");
            let name = word.to_string();
            if self.is_new(
                place,
                &format!("{name}({})", args.iter().map(ToString::to_string).collect::<Vec<_>>().join(",")),
            ) {
                self.invocations.push(Invocation { name, args, scope: scope.name.clone(), place });
            }
            return Ok(());
        }
        self.declaration(p, scope, template)
    }

    fn namespace(&mut self, p: &mut Parser, scope: &Scope) -> Result<()> {
        p.at += 1;
        p.skip_attributes()?;
        if p.is("{") {
            return self.block_of_items(p, &Scope { is_local: true, ..scope.clone() });
        }
        let mut name = p.name(true)?.plain();
        if p.takes("=") {
            let target = p.name(true)?;
            p.needs(";")?;
            let place = p.place();
            name = scope.within(&name);
            if self.is_new(place, &name) {
                let ty = Type::Named(target);
                let alias = Alias {
                    scope: scope.name.clone(),
                    template: vec![],
                    ty,
                    is_local: scope.is_local,
                    place,
                };
                self.aliases.entry(name).or_default().push(Rc::new(alias));
            }
            return Ok(());
        }
        p.takes_word("inline");
        let mut inner = scope.clone();
        for part in name.split("::") {
            inner.name = inner.within(part);
            self.namespaces.insert(inner.name.clone());
        }
        self.block_of_items(p, &inner)
    }

    fn using(&mut self, p: &mut Parser, scope: &Scope, template: Vec<TemplateParam>) -> Result<()> {
        let place = p.place();
        p.at += 1;
        if p.takes_word("namespace") {
            let target = p.name(true)?;
            p.needs(";")?;
            if self.is_new(place, &format!("using namespace {target}")) {
                let using = Using { target, is_namespace: true, place };
                self.usings.entry(scope.name.clone()).or_default().push(using);
            }
            return Ok(());
        }
        if p.peek(1).is_some_and(|t| t.is("=")) || p.peek(1).is_some_and(|t| t.is("[")) {
            let name = scope.within(&p.ident()?);
            p.skip_attributes()?;
            p.needs("=")?;
            let ty = p.type_id();
            // `using F = void(int)`
            let ty = match ty {
                Ok(ty) if p.is("(") => {
                    let (params, _) = p.params()?;
                    p.after_params();
                    Type::Function(Box::new(ty), params)
                }
                other => other?,
            };
            p.needs(";")?;
            if self.is_new(place, &name) {
                let alias =
                    Alias { scope: scope.name.clone(), template, ty, is_local: scope.is_local, place };
                self.aliases.entry(name).or_default().push(Rc::new(alias));
            }
            return Ok(());
        }
        loop {
            p.takes_word("typename");
            let target = p.name(true)?;
            if self.is_new(place, &format!("using {target}")) {
                let using = Using { target, is_namespace: false, place };
                self.usings.entry(scope.name.clone()).or_default().push(using);
            }
            if !p.takes(",") {
                break;
            }
        }
        p.needs(";")
    }

    fn typedef(&mut self, p: &mut Parser, scope: &Scope) -> Result<()> {
        p.at += 1;
        let made = if p.is_word("struct") || p.is_word("union") || p.is_word("class") {
            self.read_class(p, scope, &[])?
        } else if p.is_word("enum") {
            self.enumeration(p, scope)?
        } else {
            None
        };
        let base = match made {
            Some(name) => Type::Named(Name::of(&[&name])),
            None => p.specifiers()?.1,
        };
        loop {
            let place = p.place();
            let mut found = p.declarator(base.clone())?;
            if p.is("(") {
                let (params, _) = p.params()?;
                p.after_params();
                found.ty = Type::Function(Box::new(found.ty), params);
            }
            p.skip_attributes()?;
            let Some(name) = found.name else { bail!("a typedef without a name at `{}`", p.here()) };
            let name = scope.within(&name.plain());
            if self.is_new(place, &name) {
                let alias = Alias {
                    scope: scope.name.clone(),
                    template: vec![],
                    ty: found.ty,
                    is_local: scope.is_local,
                    place,
                };
                self.aliases.entry(name).or_default().push(Rc::new(alias));
            }
            if !p.takes(",") {
                break;
            }
        }
        p.needs(";")
    }

    /// A class, when it is defined here: its name in the scope. What goes on after it is left.
    fn read_class(
        &mut self,
        p: &mut Parser,
        scope: &Scope,
        template: &[TemplateParam],
    ) -> Result<Option<String>> {
        let (start, place) = (p.at, p.place());
        let is_union = p.is_word("union");
        p.at += 1;
        p.skip_attributes()?;
        let mut name = None;
        if p.peek(0).is_some_and(|t| t.ident().is_some()) {
            // `class EXPORT Name {`: the last of the words is the name. `struct tm time;` uses a class.
            let mut words = 1;
            while p.peek(1).is_some_and(|t| t.ident().is_some_and(|w| &**w != "final")) {
                p.at += 1;
                words += 1;
            }
            name = Some(p.name(true)?);
            if words > 1 && p.is(";") {
                p.at = start;
                return Ok(None);
            }
        }
        p.takes_word("final");
        if p.is(";") && name.is_some() {
            // It is only announced.
            p.at += 1;
            return Ok(Some(String::new()));
        }
        if !p.is("{") && !p.is(":") {
            p.at = start;
            return Ok(None);
        }
        let mut bases = Vec::new();
        if p.takes(":") {
            while !p.is("{") {
                while ["public", "private", "protected", "virtual"].iter().any(|w| p.is_word(w)) {
                    p.at += 1;
                }
                let base = Type::Named(p.name(true)?);
                bases.push(if p.takes("...") { Type::Pack(Box::new(base)) } else { base });
                if !p.takes(",") {
                    break;
                }
            }
        }
        // One for some arguments of a template has them in its name.
        let simple = match &name {
            Some(name) if name.args().is_some() => name.to_string(),
            Some(name) => name.plain(),
            None => {
                self.unnamed += 1;
                format!("(unnamed at {}:{})", place.file, place.line)
            }
        };
        let whole = scope.within(&simple);
        let is_new = self.is_new(place, &format!("class {whole}"));
        let mark = self.variables.get(&whole).map_or(0, Vec::len);
        let _ = mark;
        let inner = Scope { name: whole.clone(), is_class: true, is_local: scope.is_local };
        self.block_of_items(p, &inner)?;
        if is_new {
            let prefix = format!("{whole}::");
            let mut fields: Vec<Variable> = self
                .variables
                .range(prefix.clone()..)
                .take_while(|(n, _)| n.starts_with(&prefix))
                .flat_map(|(_, v)| v.iter())
                .filter(|v| v.scope == whole && !v.is_static)
                .map(|v| (**v).clone())
                .collect();
            fields.sort_by_key(|f| f.place);
            let class = Class {
                name: whole.clone(),
                scope: scope.name.clone(),
                template: template.to_vec(),
                bases,
                fields,
                is_union,
                place,
            };
            self.classes.entry(whole).or_default().push(Rc::new(class));
        }
        Ok(Some(simple))
    }

    fn enumeration(&mut self, p: &mut Parser, scope: &Scope) -> Result<Option<String>> {
        let (start, place) = (p.at, p.place());
        p.at += 1;
        let is_class = p.takes_word("class") || p.takes_word("struct");
        p.skip_attributes()?;
        let mut name = None;
        if p.peek(0).is_some_and(|t| t.ident().is_some()) {
            name = Some(p.name(true)?.plain());
        }
        let ty = if p.takes(":") { Some(p.type_id()?) } else { None };
        if p.is(";") && name.is_some() {
            p.at += 1;
            return Ok(Some(String::new()));
        }
        if !p.is("{") {
            p.at = start;
            return Ok(None);
        }
        p.at += 1;
        let mut values = Vec::new();
        while !p.is("}") {
            let place = p.place();
            let value = p.ident()?;
            p.skip_attributes()?;
            let given = if p.takes("=") { Some(p.assignment()?) } else { None };
            values.push((value, given, place));
            if !p.takes(",") {
                break;
            }
        }
        p.needs("}")?;
        let simple = name.unwrap_or_else(|| format!("(unnamed at {}:{})", place.file, place.line));
        let whole = scope.within(&simple);
        if self.is_new(place, &format!("enum {whole}")) {
            let found =
                Rc::new(Enum { name: whole.clone(), scope: scope.name.clone(), is_class, ty, values, place });
            for (i, (value, ..)) in found.values.iter().enumerate() {
                self.enum_values.insert(format!("{whole}::{value}"), (found.clone(), i));
                if !is_class {
                    self.enum_values.insert(scope.within(value), (found.clone(), i));
                }
            }
            self.enums.entry(whole).or_default().push(found);
        }
        Ok(Some(simple))
    }

    /// The variables behind the `}` of a class or an enum: `} x, *y;`. A class that was only announced has none.
    fn variables_of(&mut self, p: &mut Parser, scope: &Scope, ty: Type, is_static: bool) -> Result<()> {
        if matches!(&ty, Type::Named(n) if n.last().is_empty()) || p.takes(";") {
            return Ok(());
        }
        // A union without a name has its fields in what is around it.
        loop {
            let place = p.place();
            let found = p.declarator(ty.clone())?;
            let Some(name) = found.name else { bail!("a variable without a name at `{}`", p.here()) };
            let init = self.init(p)?;
            self.variable(scope, name.last(), found.ty, is_static, init, place);
            if !p.takes(",") {
                break;
            }
        }
        p.needs(";")
    }

    fn init(&mut self, p: &mut Parser) -> Result<Init> {
        Ok(if p.takes("=") {
            if p.is("{") { Init::List(p.list()?) } else { Init::Value(p.assignment()?) }
        } else if p.is("{") {
            Init::List(p.list()?)
        } else {
            Init::None
        })
    }

    fn variable(&mut self, scope: &Scope, name: &str, ty: Type, is_static: bool, init: Init, place: Place) {
        let whole = scope.within(name);
        if self.is_new(place, &whole) {
            let is_local = scope.is_local || (is_static && !scope.is_class);
            let found = Variable {
                name: whole.clone(),
                scope: scope.name.clone(),
                ty,
                is_static,
                is_local,
                init,
                place,
            };
            self.variables.entry(whole).or_default().push(Rc::new(found));
        }
    }

    /// A constructor, a destructor, a function or variables.
    fn declaration(&mut self, p: &mut Parser, scope: &Scope, template: Vec<TemplateParam>) -> Result<()> {
        let place = p.place();
        let start = p.at;
        // What stands in front of a constructor.
        while ["explicit", "inline", "constexpr", "consteval", "constinit", "virtual", "static", "extern"]
            .iter()
            .any(|w| p.is_word(w))
        {
            p.at += 1;
            if p.is("(") {
                p.skip_group()?;
            }
        }
        p.skip_attributes()?;
        let is_virtual = p.tokens[start..p.at].iter().any(|t| t.is_ident("virtual"));
        let before = p.at;
        if (p.is("~") || p.peek(0).is_some_and(|t| t.ident().is_some()))
            && let Ok(name) = p.name(true)
            && p.is("(")
        {
            let last = name.last();
            let owner =
                if name.parts.len() > 1 { &*name.parts[name.parts.len() - 2].ident } else { scope.last() };
            let owner = owner.split('<').next().unwrap_or(owner);
            let in_class = scope.is_class || name.parts.len() > 1;
            let kind = match last.strip_prefix('~') {
                Some(l) if in_class && l == owner => Some(FunctionKind::Destructor),
                None if in_class && last == owner => Some(FunctionKind::Constructor),
                _ if last.starts_with("operator ") => Some(FunctionKind::Operator),
                _ => None,
            };
            if let Some(kind) = kind {
                return self.function(p, scope, template, name, None, kind, is_virtual, false, place);
            }
        }
        p.at = before;
        if p.is_word("operator") {
            let name = p.name(true)?;
            return self.function(
                p,
                scope,
                template,
                name,
                None,
                FunctionKind::Operator,
                is_virtual,
                false,
                place,
            );
        }
        p.at = start;
        let (found, ty) = p.specifiers()?;
        if p.takes(";") {
            return Ok(());
        }
        loop {
            let declared = p.declarator(ty.clone())?;
            // A field of some bits: `unsigned x : 1`.
            if p.is(":") && scope.is_class && !p.peek(1).is_some_and(|t| t.is(":")) {
                p.at += 1;
                p.assignment()?;
            }
            let Some(name) = declared.name else { bail!("a declaration without a name at `{}`", p.here()) };
            if p.is("(") {
                let kind = if name.last().starts_with("operator") {
                    FunctionKind::Operator
                } else {
                    FunctionKind::Plain
                };
                let is_static = found.is_static;
                return self.function(
                    p,
                    scope,
                    template,
                    name,
                    Some(declared.ty),
                    kind,
                    found.is_virtual,
                    is_static,
                    place,
                );
            }
            p.skip_attributes()?;
            let init = self.init(p)?;
            if !found.is_extern {
                // `T C::x = …` is the variable of a class.
                let inner = match name.parts.len() {
                    1 => scope.clone(),
                    n => {
                        let class = Name { global: false, parts: name.parts[..n - 1].to_vec() }.plain();
                        Scope { name: scope.within(&class), is_class: true, is_local: scope.is_local }
                    }
                };
                let is_static = found.is_static || name.parts.len() > 1;
                self.variable(&inner, name.last(), declared.ty, is_static, init, place);
            }
            if !p.takes(",") {
                break;
            }
        }
        p.needs(";")
    }

    #[allow(clippy::too_many_arguments)]
    fn function(
        &mut self,
        p: &mut Parser,
        scope: &Scope,
        template: Vec<TemplateParam>,
        name: Name,
        ret: Option<Type>,
        kind: FunctionKind,
        is_virtual: bool,
        is_static: bool,
        place: Place,
    ) -> Result<()> {
        let (params, variadic) = p.params()?;
        let is_virtual = is_virtual
            || (0..6)
                .map_while(|i| p.peek(i))
                .take_while(|t| t.ident().is_some())
                .any(|t| t.is_ident("override") || t.is_ident("final"));
        let trailing = p.after_params();
        let marked = if p.takes("=") {
            let word = match p.peek(0).map(|t| &t.tok) {
                Some(Tok::Number(_)) => "0",
                Some(Tok::Ident(w)) if &**w == "default" => "default",
                Some(Tok::Ident(w)) if &**w == "delete" => "delete",
                _ => bail!("no such mark at `{}`", p.here()),
            };
            p.at += 1;
            Some(word)
        } else {
            None
        };
        let mut inits = None;
        if p.takes(":") {
            let start = p.at;
            loop {
                p.name(true)?;
                p.skip_group()?;
                p.takes("...");
                if !p.takes(",") {
                    break;
                }
            }
            inits = Some(Body { tokens: p.tokens.clone(), start, end: p.at });
        }
        let body = if p.is("{") {
            let start = p.at;
            p.skip_group()?;
            Some(Body { tokens: p.tokens.clone(), start, end: p.at })
        } else {
            ensure!(p.takes(";"), "a function goes on at `{}`", p.here());
            None
        };
        // The class of `T C::f(…)`.
        let (class, space) = if name.parts.len() > 1 {
            let class = Name { global: false, parts: name.parts[..name.parts.len() - 1].to_vec() }.plain();
            (Some(scope.within(&class)), scope.name.clone())
        } else if scope.is_class {
            (Some(scope.name.clone()), scope.name.clone())
        } else {
            (None, scope.name.clone())
        };
        let class_args = name.parts.iter().rev().nth(1).and_then(|p| p.args.clone()).unwrap_or_default();
        let is_of_class = |p: &TemplateParam| {
            let has = |t: &Type| matches!(t, Type::Named(n) if p.name.as_deref() == Some(n.last()));
            class_args.iter().any(|a| match a {
                Argument::Type(Type::Pack(t)) => has(t),
                Argument::Type(t) => has(t),
                Argument::Expr(_) => false,
            })
        };
        let template = template.into_iter().filter(|p| !is_of_class(p)).collect();
        let whole = scope.within(&name.plain());
        let signature =
            format!("{whole}({})", params.iter().map(|q| q.ty.to_string()).collect::<Vec<_>>().join(","));
        if self.is_new(place, &signature) {
            let ret = trailing.or(ret);
            let is_local = scope.is_local || (is_static && class.is_none());
            let found = Function {
                name: whole.clone(),
                class,
                scope: space,
                template,
                class_args,
                params,
                variadic,
                ret,
                is_static,
                is_virtual,
                is_local,
                kind,
                inits,
                body,
                marked,
                place,
            };
            self.functions.entry(whole).or_default().push(Rc::new(found));
        }
        Ok(())
    }
}

/// The statements of a body.
pub fn statements(body: &Body, types: &BTreeSet<Rc<str>>) -> Result<Vec<Stmt>> {
    Parser::new(&body.tokens, body.start, body.end, types).block()
}

/// What a constructor gives its bases and its fields.
pub fn initializers(body: &Body, types: &BTreeSet<Rc<str>>) -> Result<Vec<(Name, Expr)>> {
    let mut p = Parser::new(&body.tokens, body.start, body.end, types);
    let mut out = Vec::new();
    while p.peek(0).is_some() {
        let place = p.place();
        let name = p.name(true)?;
        let args = if p.is("{") { vec![p.list()?] } else { p.call_args()? };
        p.takes("...");
        let ty = Type::Named(name.clone());
        out.push((name, Expr { kind: ExprKind::Construct(ty, args), place }));
        p.takes(",");
    }
    Ok(out)
}
