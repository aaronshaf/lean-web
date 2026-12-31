//! What a tree says about the whole program: its functions by their linkers' names, and its classes with their parts.

use std::collections::{BTreeMap, HashMap};

use anyhow::{Context, Result, bail};

use super::json::{Id, Node, Tree};

/// The type of a value, as far as the steps have to tell them apart.
#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Void,
    /// A whole number, by its name in Lean: `Int32`. An enumeration is the number under it.
    Whole(&'static str),
    Single,
    Double,
    /// A pointer or a reference.
    Pointer,
    Class(Id),
    Array(Box<Ty>, usize),
}

impl Ty {
    pub fn is_scalar(&self) -> bool {
        !matches!(self, Ty::Void | Ty::Class(_) | Ty::Array(..))
    }

    pub fn lean(&self) -> &'static str {
        match self {
            Ty::Void => "Unit",
            Ty::Whole(n) => n,
            Ty::Single => "Single",
            Ty::Double => "Double",
            Ty::Pointer | Ty::Class(_) | Ty::Array(..) => "Ptr",
        }
    }

    pub fn is_signed(&self) -> bool {
        matches!(self, Ty::Whole(n) if n.starts_with("Int"))
    }
}

/// A part of a class: what stands in its cell, one behind the other.
#[derive(Clone, Debug)]
pub enum Part {
    /// Which class an object is, for its virtual functions.
    Table,
    Base(Id),
    Field(Id, Ty),
}

#[derive(Clone, Debug)]
pub struct Class {
    pub name: String,
    pub parts: Vec<Part>,
    /// How many bits each field has that says so.
    pub bits: BTreeMap<Id, usize>,
    pub is_union: bool,
    pub is_polymorphic: bool,
    pub has_end: bool,
}

pub struct Program<'t> {
    pub tree: &'t Tree,
    pub parent: Vec<Id>,
    /// The definition of each function, by the name that the linker knows.
    pub defined: HashMap<String, Id>,
    /// The classes, by their name without the arguments of their template.
    named: HashMap<String, Vec<Id>>,
    pub qualified: HashMap<Id, String>,
    pub classes: BTreeMap<Id, Class>,
    enums: HashMap<String, Vec<Id>>,
    /// The class of a member that is defined outside of it.
    holder: HashMap<Id, Id>,
    /// The names of the enumerations.
    constants: HashMap<String, Vec<Id>>,
    /// The names that stand for other types.
    aliases: HashMap<String, Vec<Id>>,
    /// Those that take arguments.
    templates: HashMap<String, Vec<Id>>,
    /// Whether a function of V8's headers reads the bytes of V8's objects.
    pub raw: HashMap<Id, bool>,
    /// The variables of the program and of its classes, by the linker's name: where their value is.
    variables: HashMap<String, Id>,
    /// The classes without a name that stand in a `typedef`, with its name.
    of_typedef: HashMap<Id, String>,
    sources: HashMap<u32, Vec<u8>>,
}

pub const NONE: Id = Id::MAX;

const NUMBERS: &[(&str, &str)] = &[
    ("bool", "Bool"),
    ("char", "Int8"),
    ("signed char", "Int8"),
    ("unsigned char", "UInt8"),
    ("char8_t", "UInt8"),
    ("short", "Int16"),
    ("unsigned short", "UInt16"),
    ("char16_t", "UInt16"),
    ("int", "Int32"),
    ("wchar_t", "Int32"),
    ("unsigned int", "UInt32"),
    ("char32_t", "UInt32"),
    ("long", "Int64"),
    ("long long", "Int64"),
    ("unsigned long", "UInt64"),
    ("unsigned long long", "UInt64"),
];

pub fn is_function(n: &Node) -> bool {
    matches!(
        n.kind.as_str(),
        "FunctionDecl" | "CXXMethodDecl" | "CXXConstructorDecl" | "CXXDestructorDecl" | "CXXConversionDecl"
    )
}

pub fn is_class(n: &Node) -> bool {
    matches!(n.kind.as_str(), "CXXRecordDecl" | "ClassTemplateSpecializationDecl" | "RecordDecl")
}

impl<'t> Program<'t> {
    pub fn of(tree: &'t Tree) -> Program<'t> {
        let mut parent = vec![NONE; tree.nodes.len()];
        for (i, n) in tree.nodes.iter().enumerate() {
            n.inner.iter().for_each(|c| parent[*c as usize] = i as Id);
        }
        let mut p = Program {
            tree,
            parent,
            defined: HashMap::new(),
            named: HashMap::new(),
            qualified: HashMap::new(),
            classes: BTreeMap::new(),
            enums: HashMap::new(),
            holder: HashMap::new(),
            constants: HashMap::new(),
            aliases: HashMap::new(),
            templates: HashMap::new(),
            raw: HashMap::new(),
            variables: HashMap::new(),
            of_typedef: HashMap::new(),
            sources: HashMap::new(),
        };
        for root in &tree.roots {
            p.walk(*root, "", false);
        }
        let names: BTreeMap<Id, String> =
            p.aliases.values().flatten().map(|id| (*id, tree.node(*id).name.clone())).collect();
        for (id, name) in names {
            // `typedef struct {…} nghttp2_buf;`
            if let Some(class) = p.declared(id).filter(|c| tree.node(*c).name.is_empty()) {
                p.of_typedef.entry(class).or_insert(name);
            }
        }
        p
    }

    fn walk(&mut self, id: Id, scope: &str, is_pattern: bool) {
        let tree = self.tree;
        let n = tree.node(id);
        if tree.same.contains_key(&id) {
            return;
        }
        let join = |name: &str| if scope.is_empty() { name.to_string() } else { format!("{scope}::{name}") };
        let mut within = scope.to_string();
        let mut children_are_patterns = is_pattern;
        match n.kind.as_str() {
            "NamespaceDecl" => {
                if !n.is("isInline") {
                    within = join(if n.name.is_empty() { "(anonymous namespace)" } else { &n.name });
                }
            }
            "VarDecl" | "VarTemplateSpecializationDecl" if !is_pattern && !n.mangled.is_empty() => {
                // One that has a value says it; then one that isn't `extern`, and one that stands outside of its class.
                let has_value = |i: Id| {
                    tree.node(i).inner.iter().any(|c| {
                        !tree.node(*c).kind.ends_with("Attr") && !tree.node(*c).kind.starts_with("Template")
                    })
                };
                let rank = |i: Id| {
                    (
                        has_value(i),
                        tree.node(i).say("storageClass") != Some("extern"),
                        !is_class(tree.node(self.parent[i as usize])),
                    )
                };
                let at = self.variables.entry(n.mangled.clone()).or_insert(id);
                if rank(id) > rank(*at) {
                    *at = id;
                }
            }
            "EnumConstantDecl" => self.constants.entry(n.name.clone()).or_default().push(id),
            "TypeAliasTemplateDecl" => {
                self.templates.entry(n.name.clone()).or_default().push(id);
                children_are_patterns = true;
            }
            "TypedefDecl" | "TypeAliasDecl" if !is_pattern => {
                self.aliases.entry(n.name.clone()).or_default().push(id);
            }
            "ClassTemplatePartialSpecializationDecl" => children_are_patterns = true,
            "ClassTemplateDecl" => {
                // The first class in it is the pattern, the others are filled in.
                let mut is_first = true;
                for c in &n.inner {
                    let is_record = is_class(tree.node(*c));
                    self.walk(*c, scope, is_pattern || is_record && is_first);
                    is_first &= !is_record;
                }
                return;
            }
            "FunctionTemplateDecl" => {
                let mut is_first = true;
                for c in &n.inner {
                    // What is behind the pattern is filled in, also for a friend that a pattern of a class declares.
                    let is_fun = is_function(tree.node(*c));
                    self.walk(*c, scope, if is_fun { is_first } else { is_pattern });
                    is_first &= !is_fun;
                }
                return;
            }
            "EnumDecl" => {
                let name = join(&n.name);
                self.enums.entry(name.clone()).or_default().push(id);
                self.qualified.insert(id, name);
                if !n.name.is_empty() && !is_pattern {
                    self.enums.entry(format!("::{}", n.name)).or_default().push(id);
                }
            }
            _ if is_class(n) => {
                within = join(&n.name);
                if n.is("completeDefinition") && !is_pattern {
                    self.named.entry(n.name.clone()).or_default().push(id);
                }
                self.qualified.insert(id, within.clone());
            }
            _ if is_function(n) => {
                // A member that is defined outside of its class says which one it is of.
                let class = n
                    .refer("parentDeclContextId")
                    .and_then(|at| tree.of.get(&at))
                    .copied()
                    .filter(|c| is_class(tree.node(*c)));
                if let Some(class) = class {
                    self.holder.insert(id, class);
                }
                within = match class.and_then(|c| self.qualified.get(&c)) {
                    Some(of) => format!("{of}::{}", n.name),
                    None => join(&n.name),
                };
                self.qualified.insert(id, within.clone());
                let has_body = n.inner.iter().any(|c| {
                    matches!(
                        tree.node(*c).kind.as_str(),
                        "CompoundStmt" | "CXXTryStmt" | "CXXCtorInitializer"
                    )
                });
                if has_body && !is_pattern && !n.mangled.is_empty() {
                    self.defined.entry(n.mangled.clone()).or_insert(id);
                }
            }
            _ => {}
        }
        for c in &n.inner {
            self.walk(*c, &within, children_are_patterns);
        }
    }

    pub fn node(&self, id: Id) -> &'t Node {
        self.tree.node(id)
    }

    /// The arguments of a class from a template, when they are short: `Value` for `Local<v8::Value>`.
    pub fn short_arguments(&self, id: Id) -> Vec<String> {
        let all: Vec<String> = arguments(self, self.node(id))
            .iter()
            .map(|a| {
                let last =
                    pieces(a.trim_start_matches("const ")).last().map_or(String::new(), |(n, _)| n.clone());
                last.replace(' ', "_")
            })
            .collect();
        let is_short = all.iter().map(String::len).sum::<usize>() <= 24
            && all.iter().all(|a| !a.is_empty() && a.chars().all(|c| c.is_alphanumeric() || c == '_'));
        if is_short { all } else { vec![] }
    }

    /// Whether a class has several functions of one name.
    pub fn is_overloaded(&self, class: Id, name: &str) -> bool {
        self.node(class)
            .inner
            .iter()
            .filter(|c| {
                self.node(**c).name == name
                    && (is_function(self.node(**c)) || self.node(**c).kind == "FunctionTemplateDecl")
            })
            .count()
            > 1
    }

    /// Where a node is: its file from the folder that it was read from, and its line.
    pub fn place(&self, n: &Node) -> String {
        let file = &self.tree.files[n.file as usize];
        let file = match super::json::short(file) {
            of_node if of_node != file => of_node,
            _ => file.rsplit("/include/").next().unwrap_or(file),
        };
        format!("{}:{}", file.rsplit("/forms/").next().unwrap_or(file), n.line)
    }

    pub fn referred(&self, n: &Node, key: &str) -> Option<Id> {
        self.tree.of.get(&n.refer(key)?).copied()
    }

    /// The nearest node around that `is` one.
    pub fn around(&self, mut id: Id, is: impl Fn(&Node) -> bool) -> Option<Id> {
        while id != NONE {
            if is(self.node(id)) {
                return Some(id);
            }
            id = self.parent[id as usize];
        }
        None
    }

    fn is_within(&self, mut id: Id, of: Id) -> bool {
        while id != NONE {
            if id == of {
                return true;
            }
            id = self.parent[id as usize];
        }
        false
    }

    /// Whether the member of a call stands behind `::`: `b->Base::f()`. The tree doesn't say it.
    pub fn is_qualified(&mut self, n: &Node) -> bool {
        let tree = self.tree;
        let text = self
            .sources
            .entry(n.text)
            .or_insert_with(|| std::fs::read(&tree.files[n.text as usize]).unwrap_or_default());
        let before = text.get(..n.end as usize).unwrap_or_default().trim_ascii_end();
        before.ends_with(b"::")
    }

    /// The word at which a node begins in its file.
    pub fn word_at(&mut self, n: &Node) -> String {
        self.text_of(n).chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect()
    }

    /// The text of a node without its last word.
    pub fn text_of(&mut self, n: &Node) -> String {
        let tree = self.tree;
        let text = self
            .sources
            .entry(n.text)
            .or_insert_with(|| std::fs::read(&tree.files[n.text as usize]).unwrap_or_default());
        String::from_utf8_lossy(text.get(n.start as usize..=n.end as usize).unwrap_or_default()).into_owned()
    }

    /// The type of a text that clang wrote, for a node in `from`.
    pub fn ty(&self, text: &str, from: Id) -> Result<Ty> {
        let mut t = text.trim();
        if t.ends_with('&')
            || t.ends_with('*')
            || t.ends_with("*const")
            || t.ends_with("*volatile")
            || t.ends_with("*restrict")
            || t.ends_with("*const restrict")
        {
            return Ok(Ty::Pointer);
        }
        // What the compiler makes of a type: `__remove_const(T)`. The type of a function has a space before its parameters.
        if let Some((how, of)) = t.strip_suffix(')').and_then(|t| t.split_once('('))
            && how.starts_with("__")
            && how.chars().all(|c| c.is_alphanumeric() || c == '_')
        {
            return match how {
                "__remove_const"
                | "__remove_volatile"
                | "__remove_cv"
                | "__remove_cvref"
                | "__remove_reference_t"
                | "__decay" => self.ty(of.trim_end_matches(['&', ' ']), from),
                "__add_pointer" | "__add_lvalue_reference" | "__add_rvalue_reference" => Ok(Ty::Pointer),
                _ => bail!("the type `{t}`"),
            };
        }
        if t == "std::nullptr_t" || t == "nullptr_t" {
            return Ok(Ty::Pointer);
        }
        // An array says its sizes behind the element: `int[2][3]`.
        if t.ends_with(']') {
            let open = first_bracket(t).with_context(|| format!("the type `{t}`"))?;
            let close = open + t[open..].find(']').unwrap_or(0);
            // `char rest[]` at the end of a structure has no bytes of its own.
            let n: usize = if t[open + 1..close].is_empty() {
                0
            } else {
                t[open + 1..close].parse().with_context(|| format!("the size of `{t}`"))?
            };
            let of = format!("{}{}", &t[..open], &t[close + 1..]);
            return Ok(Ty::Array(Box::new(self.ty(&of, from)?), n));
        }
        let is_function = !t.contains("(lambda at")
            && !t.contains("(unnamed")
            && !t.contains("(anonymous")
            && !t.trim_start_matches("const ").trim_start_matches("volatile ").starts_with("_Atomic(")
            && (t.ends_with(')')
                || t.ends_with(") const")
                || t.ends_with(") noexcept")
                || t.ends_with(") const noexcept"));
        let is_member = t.ends_with("::*") || t.contains("::*)");
        if t.contains("(*") || is_member || is_function || t.starts_with("auto (") {
            return Ok(Ty::Pointer);
        }
        t = bare(t);
        // The list of the arguments behind `...`, which clang has without a declaration: 24 bytes.
        if t.trim_start_matches("struct ") == "__va_list_tag" {
            return Ok(Ty::Array(Box::new(Ty::Whole("UInt64")), 3));
        }
        match t {
            "void" => return Ok(Ty::Void),
            "float" => return Ok(Ty::Single),
            "double" => return Ok(Ty::Double),
            _ => {}
        }
        if t == "_Bool" {
            return Ok(Ty::Whole("Bool"));
        }
        if let Some((_, lean)) = NUMBERS.iter().find(|(n, _)| *n == t) {
            return Ok(Ty::Whole(lean));
        }
        if let Some(of) = t.strip_prefix("_Atomic(").and_then(|t| t.strip_suffix(')')) {
            return self.ty(of, from);
        }
        if let Some(ids) = self.enums.get(t) {
            return self.under_enum(ids[0], from);
        }
        let last = pieces(t).last().map(|(n, _)| n.clone()).unwrap_or_default();
        if !last.is_empty()
            && let Some(ids) = self.enums.get(&format!("::{last}"))
        {
            // One of a class or of a function, whose arguments or name the text says otherwise.
            let near = self.nearest(ids.clone(), from);
            let known: Vec<Ty> = near.iter().filter_map(|id| self.under_enum(*id, from).ok()).collect();
            if !known.is_empty() && known.len() == near.len() && known.iter().all(|t| *t == known[0]) {
                return Ok(known[0].clone());
            }
        }
        if t == "long double" || t.ends_with("__int128") {
            bail!("the type `{t}`");
        }
        if t.contains("(unnamed enum at") || t.contains("(anonymous enum at") {
            let is_there = |id: &&Id| {
                let n = self.node(**id);
                n.name.is_empty() && t.contains(&format!("{}:{}:", self.tree.files[n.file as usize], n.line))
            };
            if let Some(id) = self.enums.values().flatten().find(is_there) {
                return self.under_enum(*id, from);
            }
        }
        if let Some(id) = self.alias(t, from) {
            let n = self.node(id);
            let whole = bare(n.whole_type());
            if whole != t {
                return self.ty(whole, id);
            }
            // `typedef enum { … } X;`: what stands in the declaration has no name of its own.
            if let Some(of) = self.declared(id) {
                return if self.node(of).kind == "EnumDecl" {
                    self.under_enum(of, from)
                } else {
                    Ok(Ty::Class(self.definition_of(of)))
                };
            }
        }
        // A template that stands for another type: the declaration says which, and clang has filled it in where it is used.
        match self.class_named(t, from) {
            Ok(id) => Ok(Ty::Class(id)),
            Err(why) => match self.filled(t, from).or_else(|| self.everywhere(t)) {
                Some(of) if of != t => self.ty(&of, from),
                _ => Err(why),
            },
        }
    }

    /// The class or the enumeration that a declaration of another name for it has in it.
    /// The name of a class; one without a name has that of the `typedef` that it stands in: `nghttp2_buf`.
    pub fn name_of_class(&self, id: Id) -> String {
        let whole = self.qualified.get(&id).cloned().unwrap_or_default();
        if !self.node(id).name.is_empty() {
            return whole;
        }
        let own = self.of_typedef.get(&id).map_or("", String::as_str);
        if own.is_empty() { whole } else { format!("{whole}{own}") }
    }

    fn declared(&self, id: Id) -> Option<Id> {
        let n = self.node(id);
        let is_own = |of: &Id| {
            let of = self.node(*of);
            is_class(of) || of.kind == "EnumDecl"
        };
        n.inner.iter().find_map(|c| {
            let c_ = self.node(*c);
            self.referred(c_, "ownedTagDecl")
                .or_else(|| self.referred(c_, "decl"))
                .filter(is_own)
                .or_else(|| self.declared(*c))
        })
    }

    /// What some templates of C++'s library stand for. Each is what its declaration says, for a program without exceptions.
    fn filled(&self, t: &str, from: Id) -> Option<String> {
        let bare = t.trim_start_matches("std::").trim_start_matches("__1::");
        let (name, args) = split_args(bare);
        let first = args.first()?;
        Some(match name.as_str() {
            // __utility/exception_guard.h:94
            "__exception_guard" => format!("std::__exception_guard_noexceptions<{first}>"),
            // __utility/swap.h:34, for a type that can be moved
            "__swap_result_t" => "void".to_string(),
            "__add_lvalue_reference_t" | "add_lvalue_reference_t" => format!("{first} &"),
            "add_pointer_t" | "__add_pointer_t" => format!("{first} *"),
            "conditional_t" | "_If" | "__conditional_t" if args.len() == 3 => match first.as_str() {
                "true" | "1" => args[1].clone(),
                "false" | "0" => args[2].clone(),
                _ => return None,
            },
            "enable_if_t" | "__enable_if_t" => args.get(1).cloned().unwrap_or_else(|| "void".to_string()),
            _ => {
                let plain = self.plain_argument(t, from);
                if plain != t {
                    return Some(plain);
                }
                return self.a_template(t);
            }
        })
    }

    /// What `BaseObjectPtr<Blob>` stands for: the type in its declaration, with the arguments in the place of the parameters.
    fn a_template(&self, t: &str) -> Option<String> {
        let (name, args) = split_args(t);
        let all = self.templates.get(name.rsplit("::").next()?)?;
        let mut found = all.iter().filter_map(|id| {
            let parts = &self.node(*id).inner;
            let of = parts.iter().find(|c| self.node(**c).kind == "TypeAliasDecl")?;
            let params: Vec<&str> = parts
                .iter()
                .filter(|c| self.node(**c).kind.ends_with("ParmDecl"))
                .map(|c| self.node(*c).name.as_str())
                .collect();
            if params.len() != args.len() || self.node(params_owner(self, *id)?).is("isPack") {
                return None;
            }
            let mut out = String::new();
            let mut word = String::new();
            for c in self.node(*of).ty.chars().chain(['\0']) {
                if c.is_alphanumeric() || c == '_' {
                    word.push(c);
                    continue;
                }
                match params.iter().position(|p| *p == word) {
                    Some(i) => out += &args[i],
                    None => out += &word,
                }
                word.clear();
                if c != '\0' {
                    out.push(c);
                }
            }
            Some(out)
        });
        let first = found.next()?;
        found.all(|f| f == first).then_some(first)
    }

    /// Whether the arguments that a text leaves out are those that the template takes when nobody writes them: numbers, as `size_t N = 1024`.
    fn are_defaults(&self, class: Id, written: usize) -> bool {
        let up = self.parent[class as usize];
        if up == NONE || self.node(up).kind != "ClassTemplateDecl" {
            return false;
        }
        let mut first = up;
        while let Some(before) = self.referred(self.node(first), "previousDecl") {
            first = before;
        }
        let params: Vec<Id> = self
            .node(first)
            .inner
            .iter()
            .copied()
            .filter(|c| self.node(*c).kind.ends_with("ParmDecl"))
            .collect();
        let given = arguments(self, self.node(class));
        params.len() == given.len()
            && (written..given.len()).all(|i| {
                let own =
                    self.node(params[i]).inner.iter().find(|c| self.node(**c).kind == "TemplateArgument");
                own.and_then(|a| self.value_said(*a)).is_some_and(|v| v == given[i])
            })
    }

    /// A name that stands for one type wherever the program declares it.
    fn everywhere(&self, t: &str) -> Option<String> {
        let all = self.aliases.get(t.rsplit("::").next()?)?;
        let first = self.node(all[0]).whole_type();
        (first != t
            && !first.contains("type-parameter")
            && all.iter().all(|a| self.node(*a).whole_type() == first))
        .then(|| first.to_string())
    }

    /// Whether a type is a reference, also under another name: `reference`.
    pub fn is_reference(&self, text: &str, from: Id) -> bool {
        let t = text.trim();
        if t.ends_with('&') {
            return true;
        }
        let t = t.trim_start_matches("const ").trim_start_matches("typename ");
        if self.filled(t, from).is_some_and(|f| f != t && self.is_reference(&f, from)) {
            return true;
        }
        self.alias(t, from).is_some_and(|id| {
            let n = self.node(id);
            n.whole_type() != t && self.is_reference(n.whole_type(), id)
        })
    }

    /// The declaration of a name that stands for another type: in the class or the namespace that the text names, or around `from`.
    fn alias(&self, t: &str, from: Id) -> Option<Id> {
        let pieces = pieces(t);
        let (last, args) = pieces.last()?;
        let ids = self.aliases.get(last)?;
        if !args.is_empty() {
            return None;
        }
        if pieces.len() == 1 {
            // A name without its class is one that is around the place where it stands.
            let mut at = self.parent[from as usize];
            while at != NONE {
                let holder = |id: &Id| {
                    let up = self.parent[*id as usize];
                    if up != NONE && self.node(up).kind == "DeclStmt" { self.parent[up as usize] } else { up }
                };
                if let Some(id) = ids.iter().find(|id| holder(id) == at) {
                    return Some(*id);
                }
                if let Some(class) = self.holder.get(&at)
                    && let Some(id) = self.alias_in(*class, last)
                {
                    return Some(id);
                }
                at = self.parent[at as usize];
            }
            // Or one of no class and no namespace, as those of C are.
            return ids.iter().copied().find(|id| {
                let up = self.parent[*id as usize];
                up == NONE || self.node(up).kind == "LinkageSpecDecl"
            });
        }
        let end = t.len() - last.len() - 2;
        if let Ok(class) = self.class_named(&t[..end], from) {
            return self.alias_in(class, last);
        }
        let scope: Vec<&str> = pieces[..pieces.len() - 1].iter().map(|(n, _)| n.as_str()).collect();
        let scope = scope.join("::");
        ids.iter().copied().find(|id| self.scope_of(*id) == scope)
    }

    fn alias_in(&self, class: Id, name: &str) -> Option<Id> {
        let n = self.node(class);
        let is_alias = |c: &&Id| {
            matches!(self.node(**c).kind.as_str(), "TypedefDecl" | "TypeAliasDecl")
                && self.node(**c).name == name
        };
        if let Some(id) = n.inner.iter().find(is_alias) {
            return Some(*id);
        }
        n.types.iter().filter(|(k, _)| k == "base").find_map(|(_, b)| match self.ty(b, class) {
            Ok(Ty::Class(b)) => self.alias_in(b, name),
            _ => None,
        })
    }

    /// The namespaces around a node, as `std`. One without a name, or an inline one, says nothing.
    pub fn scope_of(&self, id: Id) -> String {
        let mut names = Vec::new();
        let mut at = self.parent[id as usize];
        while at != NONE {
            let n = self.node(at);
            if n.kind == "NamespaceDecl" && !n.is("isInline") && !n.name.is_empty() {
                names.insert(0, n.name.clone());
            } else if is_class(n) || is_function(n) {
                names.insert(0, "?".to_string());
            }
            at = self.parent[at as usize];
        }
        names.join("::")
    }

    fn under_enum(&self, id: Id, from: Id) -> Result<Ty> {
        let n = self.node(id);
        if let Some(t) = n.other_type("fixedUnderlyingType") {
            return self.ty(t, from);
        }
        // The smallest type from `int`'s size on that has all of its values, without a sign when none is below 0.
        let values = self.values_of(id)?;
        let (least, most) =
            (values.iter().map(|v| v.1).min().unwrap_or(0), values.iter().map(|v| v.1).max().unwrap_or(0));
        Ok(Ty::Whole(
            match (
                least < 0,
                most > if least < 0 { i32::MAX as i128 } else { u32::MAX as i128 }
                    || least < i32::MIN as i128,
            ) {
                (false, false) => "UInt32",
                (false, true) => "UInt64",
                (true, false) => "Int32",
                (true, true) => "Int64",
            },
        ))
    }

    /// An argument without the names that stand for other types around `from`: `iterator`, `typename X<int>::type`.
    fn plain_argument(&self, a: &str, from: Id) -> String {
        let last = a.rsplit("::").next().unwrap_or(a);
        if a.contains("::")
            && last.chars().all(|c| c.is_alphanumeric() || c == '_')
            && let Some(all) = self.constants.get(last)
        {
            let scope = a.trim_end_matches(last).trim_end_matches("::");
            let is_there = |id: &&Id| {
                self.qualified
                    .get(&self.parent[**id as usize])
                    .is_some_and(|q| q.ends_with(scope) || scope.ends_with(q.as_str()))
            };
            if let Some(id) = all.iter().find(is_there)
                && let Ok(n) = self.enumerated(*id)
            {
                return n.to_string();
            }
        }
        let bare = a.trim_start_matches("typename ");
        let tail = bare.trim_end_matches(['*', '&', ' ']);
        let rest = &bare[tail.len()..];
        let is_const = tail.starts_with("const ");
        let t = tail.trim_start_matches("const ");
        for name in [
            "__unwrap_ref_decay_t<",
            "__remove_cvref_t<",
            "__libcpp_remove_reference_t<",
            "remove_reference_t<",
            "__decay_t<",
            "decay_t<",
        ] {
            if let Some(inner) =
                t.trim_start_matches("std::").strip_prefix(name).and_then(|t| t.strip_suffix('>'))
            {
                let inner = inner.trim_end_matches(['&', ' ']);
                return format!(
                    "{}{}{rest}",
                    if is_const { "const " } else { "" },
                    self.plain_argument(inner, from)
                );
            }
        }
        if let Some(id) = self.alias(t, from) {
            let n = self.node(id);
            if n.whole_type() != t {
                return format!(
                    "{}{}{rest}",
                    if is_const { "const " } else { "" },
                    self.plain_argument(n.whole_type(), id)
                );
            }
        }
        // The arguments of an argument: `std::span<const uint8_t>`.
        if t.ends_with('>') && !t.contains("::*") && !t.contains("(lambda") {
            let (name, args) = split_args(t);
            if !args.is_empty() && !name.contains("::type") {
                let own: Vec<String> = args.iter().map(|x| self.plain_argument(x, from)).collect();
                if own != args {
                    return format!(
                        "{}{name}<{}>{rest}",
                        if is_const { "const " } else { "" },
                        own.join(", ")
                    );
                }
            }
        }
        a.to_string()
    }

    /// The class with its parts, for a declaration that only names it.
    fn definition_of(&self, id: Id) -> Id {
        let n = self.node(id);
        if n.is("completeDefinition") {
            return id;
        }
        let same = |c: &&Id| {
            self.qualified.get(c) == self.qualified.get(&id)
                && arguments(self, self.node(**c)) == arguments(self, n)
        };
        self.named.get(&n.name).and_then(|all| all.iter().find(same)).copied().unwrap_or(id)
    }

    /// The number of a name of an enumeration: what it says, or one more than the one before.
    pub fn enumerated(&self, id: Id) -> Result<i128> {
        let all = self.values_of(self.parent[id as usize])?;
        all.into_iter().find(|(c, _)| *c == id).map(|(_, v)| v).context("a name of an enumeration")
    }

    /// The names of an enumeration with their numbers.
    fn values_of(&self, id: Id) -> Result<Vec<(Id, i128)>> {
        let (mut out, mut last) = (Vec::new(), -1);
        for c in &self.node(id).inner {
            let n = self.node(*c);
            if n.kind != "EnumConstantDecl" {
                continue;
            }
            let is_bare = n
                .inner
                .iter()
                .all(|i| self.node(*i).kind.ends_with("Comment") || self.node(*i).kind.ends_with("Attr"));
            last = match n.inner.iter().find_map(|i| self.value_said(*i)) {
                Some(v) => v.parse::<i128>()?,
                None if is_bare => last + 1,
                None => bail!("the value of `{}`", n.name),
            };
            out.push((*c, last));
        }
        Ok(out)
    }

    fn value_said(&self, id: Id) -> Option<&str> {
        let n = self.node(id);
        n.say("value")
            .filter(|_| n.kind == "ConstantExpr" || n.kind == "IntegerLiteral")
            .or_else(|| n.inner.iter().find_map(|c| self.value_said(*c)))
    }

    /// The classes that a class is in, the outermost first, with it.
    fn chain(&self, id: Id) -> Vec<Id> {
        let mut out = vec![id];
        let mut at = self.parent[id as usize];
        while at != NONE {
            if is_class(self.node(at)) {
                out.insert(0, at);
            }
            at = self.parent[at as usize];
        }
        out
    }

    fn class_named(&self, t: &str, from: Id) -> Result<Id> {
        let t = match t {
            "std::string" | "string" => "std::basic_string<char>",
            "std::string_view" | "string_view" => "std::basic_string_view<char>",
            "std::u16string" => "std::basic_string<char16_t>",
            "std::u16string_view" => "std::basic_string_view<char16_t>",
            _ => t,
        };
        // The arguments may stand under names that only the code around knows.
        let mut pieces = pieces(t);
        for (_, args) in &mut pieces {
            for a in args.iter_mut() {
                *a = self.plain_argument(a, from);
            }
        }
        let args = pieces.last().map(|(_, a)| a.clone()).unwrap_or_default();
        let last = pieces.last().map_or("", |(n, _)| n.as_str());
        let key = if last.starts_with("(lambda at")
            || last.starts_with("(unnamed")
            || last.starts_with("(anonymous ") && last != "(anonymous namespace)"
        {
            ""
        } else {
            last
        };
        let t = if key.is_empty() { &t[t.rfind(last).unwrap_or(0)..] } else { t };
        let all = self.named.get(key).cloned().unwrap_or_default();
        let fits = |id: &Id| -> bool {
            let n = self.node(*id);
            if key.is_empty() {
                // A lambda, or a class without a name, is known by its place.
                let place = format!("{}:{}:", self.tree.files[n.file as usize], n.line);
                return t.contains(&place)
                    && (n.is("isLambda") == t.contains("(lambda at"))
                    && column_of(self, n, t);
            }
            // Each class around has its name and its arguments in the text, as far as the text goes.
            let chain = self.chain(*id);
            let mut it = pieces.iter().rev();
            for c in chain.iter().rev() {
                let Some((name, args)) = it.next() else { return true };
                let c = self.node(*c);
                let given = arguments(self, c);
                if *name != c.name
                    || args.len() > given.len()
                    || !args.iter().zip(&given).all(|(a, g)| same_type(a, g))
                {
                    return false;
                }
            }
            // And what stands before them is a namespace, or a function.
            let whole = self.qualified.get(id).map_or("", String::as_str);
            it.all(|(n, _)| whole.split("::").any(|w| w == n))
        };
        let mut found: Vec<Id> = all.iter().copied().filter(fits).collect();
        if found.len() > 1 {
            // The name with all that is before it.
            let names: Vec<&str> = pieces.iter().map(|(n, _)| n.as_str()).collect();
            let whole = names.join("::");
            let same: Vec<Id> =
                found.iter().copied().filter(|c| self.qualified.get(c) == Some(&whole)).collect();
            if !same.is_empty() {
                found = same;
            }
        }
        if found.len() > 1 && !args.is_empty() {
            // The one whose arguments are the same to the letter.
            let same: Vec<Id> = found
                .iter()
                .copied()
                .filter(|c| arguments(self, self.node(*c)).iter().zip(&args).all(|(g, a)| g == a))
                .collect();
            if !same.is_empty() {
                found = same;
            }
        }
        if found.len() > 1 {
            // The one that is nearest comes first, then one whose arguments are all written.
            found = self.nearest(found, from);
            if found.len() > 1 {
                // An argument that is a class has to be that one, and not one of the same name in another.
                let wanted: Vec<Option<Id>> = args
                    .iter()
                    .map(|a| match self.ty(a, from) {
                        Ok(Ty::Class(c)) => Some(c),
                        _ => None,
                    })
                    .collect();
                let same: Vec<Id> = found
                    .iter()
                    .copied()
                    .filter(|c| {
                        let given: Vec<Id> = self
                            .node(*c)
                            .inner
                            .iter()
                            .copied()
                            .filter(|a| self.node(*a).kind == "TemplateArgument")
                            .collect();
                        wanted.iter().zip(&given).all(|(w, g)| {
                            w.is_none_or(|w| {
                                let mut named = Vec::new();
                                self.records(*g, &mut named);
                                named.is_empty()
                                    || named.iter().any(|n| {
                                        *n == w
                                            || self.node(*n).name == self.node(w).name
                                                && self.definition_of(*n) == w
                                    })
                            })
                        })
                    })
                    .collect();
                if !same.is_empty() {
                    found = same;
                }
            }
            if found.len() > 1 {
                let same: Vec<Id> =
                    found.iter().copied().filter(|c| self.are_defaults(*c, args.len())).collect();
                if !same.is_empty() {
                    found = same;
                }
            }
            if found.len() > 1 {
                let whole: Vec<Id> = found
                    .iter()
                    .copied()
                    .filter(|c| arguments(self, self.node(*c)).len() == args.len())
                    .collect();
                if !whole.is_empty() {
                    found = whole;
                }
            }
            if found.len() > 1 {
                let defaults: Vec<Id> = found
                    .iter()
                    .copied()
                    .filter(|c| {
                        let all = arguments(self, self.node(*c));
                        all[args.len()..].iter().all(|a| is_default(a, &args))
                    })
                    .collect();
                if !defaults.is_empty() {
                    found = defaults;
                }
            }
        }
        match found[..] {
            [one] => Ok(one),
            [] => {
                // A class of the function around, whose type says only its last name.
                bail!("the class `{t}`")
            }
            _ => bail!("one of {} classes `{t}`", found.len()),
        }
    }

    /// Those that are in the smallest piece of the program around `from`, or that the arguments of its template name.
    fn nearest(&self, all: Vec<Id>, from: Id) -> Vec<Id> {
        let mut at = from;
        while at != NONE {
            if let Some(class) = self.holder.get(&at) {
                let near: Vec<Id> = all.iter().copied().filter(|c| self.is_within(*c, *class)).collect();
                if !near.is_empty() {
                    return near;
                }
            }
            let near: Vec<Id> = all.iter().copied().filter(|c| self.is_within(*c, at)).collect();
            if !near.is_empty() {
                return near;
            }
            let n = self.node(at);
            if is_function(n) || is_class(n) {
                let mut named = Vec::new();
                for c in n.inner.iter().filter(|c| self.node(**c).kind == "TemplateArgument") {
                    self.records(*c, &mut named);
                }
                let near: Vec<Id> = all.iter().copied().filter(|c| named.contains(c)).collect();
                if !near.is_empty() {
                    return near;
                }
            }
            at = self.parent[at as usize];
        }
        all
    }

    fn records(&self, id: Id, out: &mut Vec<Id>) {
        let n = self.node(id);
        out.extend(self.referred(n, "decl"));
        n.inner.iter().for_each(|c| self.records(*c, out));
    }

    pub fn class(&mut self, id: Id) -> Result<Class> {
        if let Some(c) = self.classes.get(&id) {
            return Ok(c.clone());
        }
        let n = self.node(id);
        let mut parts = Vec::new();
        let mut is_polymorphic = n.is("isPolymorphic");
        let mut table_in_base = false;
        for (key, base) in &n.types {
            if key == "virtualBase" {
                bail!("the virtual base `{base}`");
            }
            if key == "base" {
                let Ty::Class(b) = self.ty(base, id)? else { bail!("the base `{base}`") };
                let of = self.class(b)?;
                table_in_base |= of.is_polymorphic;
                parts.push(Part::Base(b));
            }
        }
        is_polymorphic |= table_in_base;
        if is_polymorphic && !table_in_base {
            parts.insert(0, Part::Table);
        }
        for c in &n.inner {
            let f = self.node(*c);
            if f.kind == "FieldDecl" {
                let ty = self.ty(f.whole_type(), *c)?;
                parts.push(Part::Field(*c, ty));
            }
        }
        let name = self.qualified.get(&id).cloned().unwrap_or_default();
        // A structure of C ends without a word.
        let has_end = n.is("definition") && !n.is("dtor.trivial");
        let mut bits = BTreeMap::new();
        for c in &n.inner {
            let f = self.node(*c);
            if f.kind == "FieldDecl" && f.is("isBitfield") {
                let width = f
                    .inner
                    .iter()
                    .find_map(|w| self.node(*w).say("value"))
                    .context("the width of a field")?;
                bits.insert(*c, width.parse()?);
            }
        }
        let class =
            Class { name, parts, bits, is_union: n.say("tagUsed") == Some("union"), is_polymorphic, has_end };
        self.classes.insert(id, class.clone());
        Ok(class)
    }

    /// The steps that a cast between a class and its base goes, by the names of the bases that the tree gives. The class may stand under a name that
    /// several classes declare: then all of them have to give the same steps.
    pub fn steps_of_cast(
        &mut self,
        derived: &str,
        names: &[String],
        base: Option<&Ty>,
        from: Id,
    ) -> Result<(Id, Vec<usize>)> {
        let mut all = Vec::new();
        match self.ty(derived, from) {
            Ok(Ty::Class(c)) => all.push(c),
            Ok(t) => bail!("a base of {t:?}"),
            Err(why) => {
                let last = derived.trim_start_matches("const ").rsplit("::").next().unwrap_or("").to_string();
                for a in self.aliases.get(&last).cloned().unwrap_or_default() {
                    if let Ok(Ty::Class(c)) = self.ty(self.node(a).whole_type(), a) {
                        all.push(c);
                    }
                }
                if all.is_empty() {
                    return Err(why);
                }
            }
        }
        let mut found: Vec<(Id, Vec<usize>)> = Vec::new();
        for mut at in all {
            let whole = at;
            let mut steps = Vec::new();
            for name in names {
                let bases: Vec<(usize, Id)> = self
                    .class(at)?
                    .parts
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| match p {
                        Part::Base(b) if self.node(*b).name == *name => Some((i, *b)),
                        _ => None,
                    })
                    .collect();
                // Two bases of one name, such as the elements of a tuple: the type of the cast says which.
                let (i, b) = match bases[..] {
                    [] => break,
                    [one] => one,
                    _ => {
                        let Some(Ty::Class(wanted)) = base else { bail!("one of several bases `{name}`") };
                        let mut leads = Vec::new();
                        for (i, b) in bases {
                            if self.path_to(b, *wanted)?.is_some() {
                                leads.push((i, b));
                            }
                        }
                        let [one] = leads[..] else { bail!("one of several bases `{name}`") };
                        one
                    }
                };
                steps.push(i);
                at = b;
            }
            if steps.len() == names.len() && !found.iter().any(|(_, s)| *s == steps) {
                found.push((whole, steps));
            }
        }
        match found.len() {
            1 => Ok(found.remove(0)),
            0 => bail!("the bases {names:?} of `{derived}`"),
            _ => bail!("the bases {names:?} of one of several `{derived}`"),
        }
    }

    /// The parts that lead from a class to a field that may be in a union without a name.
    pub fn way_to(&mut self, class: Id, f: Id) -> Result<Vec<usize>> {
        let parts = self.class(class)?.parts;
        let f = if self.node(f).kind == "IndirectFieldDecl" { None } else { Some(f) };
        self.way_in(&parts, f, "")?.context("a field")
    }

    pub fn way_to_name(&mut self, class: Id, name: &str) -> Result<(Vec<usize>, Id)> {
        let parts = self.class(class)?.parts;
        let way = self.way_in(&parts, None, name)?.with_context(|| format!("the field `{name}`"))?;
        let mut at = parts;
        let mut field = NONE;
        for i in &way {
            let Part::Field(f, t) = at[*i].clone() else { bail!("the field `{name}`") };
            field = f;
            at = match t {
                Ty::Class(c) => self.class(c)?.parts,
                _ => vec![],
            };
        }
        Ok((way, field))
    }

    fn way_in(&mut self, parts: &[Part], f: Option<Id>, name: &str) -> Result<Option<Vec<usize>>> {
        for (i, p) in parts.iter().enumerate() {
            let Part::Field(g, t) = p else { continue };
            if f == Some(*g) || f.is_none() && self.node(*g).name == name {
                return Ok(Some(vec![i]));
            }
            if self.node(*g).name.is_empty()
                && let Ty::Class(c) = t
            {
                let inner = self.class(*c)?.parts;
                if let Some(mut way) = self.way_in(&inner, f, name)? {
                    way.insert(0, i);
                    return Ok(Some(way));
                }
            }
        }
        Ok(None)
    }

    /// The steps from a class to one of its bases, by the names in the tree.
    pub fn path_to(&mut self, from: Id, to: Id) -> Result<Option<Vec<usize>>> {
        if from == to {
            return Ok(Some(vec![]));
        }
        for (i, part) in self.class(from)?.parts.iter().enumerate() {
            if let Part::Base(b) = part
                && let Some(mut rest) = self.path_to(*b, to)?
            {
                rest.insert(0, i);
                return Ok(Some(rest));
            }
        }
        Ok(None)
    }
}

/// The last parameter of a template.
fn params_owner(p: &Program, id: Id) -> Option<Id> {
    p.node(id).inner.iter().copied().rfind(|c| p.node(*c).kind.ends_with("ParmDecl"))
}

/// A type without the words that say what kind it is: `struct uv_loop_s` is `uv_loop_s`.
fn bare(text: &str) -> &str {
    let mut t = text.trim();
    loop {
        let before = t;
        for word in ["const ", "volatile ", "struct ", "class ", "union ", "enum ", "typename "] {
            t = t.strip_prefix(word).unwrap_or(t);
        }
        if t == before {
            return t;
        }
    }
}

fn column_of(p: &Program, n: &Node, t: &str) -> bool {
    // Two lambdas on a line: the type of the expression around says which it is.
    let Some(i) = p.tree.of.get(&n.at) else { return true };
    let up = p.parent[*i as usize];
    if up == NONE || p.node(up).kind != "LambdaExpr" {
        return true;
    }
    let own = p.node(up).ty.as_str();
    own.trim_start_matches("const ") == t || t.contains(own)
}

fn first_bracket(t: &str) -> Option<usize> {
    let mut depth = 0;
    for (i, c) in t.char_indices() {
        match c {
            '<' | '(' => depth += 1,
            '>' | ')' => depth -= 1,
            '[' if depth == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

/// `std::map<int, char>::iterator` is `std`, then `map` with `int` and `char`, then `iterator`.
fn pieces(t: &str) -> Vec<(String, Vec<String>)> {
    let mut out = Vec::new();
    let (mut depth, mut start) = (0, 0);
    let b = t.as_bytes();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'<' | b'(' | b'{' => depth += 1,
            b'>' | b')' | b'}' if i == 0 || b[i - 1] != b'-' => depth -= 1,
            b':' if depth == 0 && b.get(i + 1) == Some(&b':') => {
                out.push(split_args(&t[start..i]));
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(split_args(&t[start..]));
    out
}

/// `map<int, char>` is `map` with `int` and `char`; the last arguments count.
fn split_args(t: &str) -> (String, Vec<String>) {
    let (mut depth, mut name, mut args, mut arg) = (0, String::new(), Vec::new(), String::new());
    let chars: Vec<char> = t.chars().collect();
    for (i, c) in chars.iter().enumerate() {
        match c {
            '<' if i > 0 && (chars[i - 1].is_alphanumeric() || chars[i - 1] == '_' || depth > 0) => {
                depth += 1;
                if depth == 1 {
                    args.clear();
                    arg.clear();
                    continue;
                }
            }
            '(' | '{' if depth > 0 => depth += 1,
            ')' | '}' if depth > 1 => depth -= 1,
            '>' if depth > 0 && chars[i - 1] != '-' => {
                depth -= 1;
                if depth == 0 {
                    if !arg.trim().is_empty() {
                        args.push(arg.trim().to_string());
                    }
                    continue;
                }
            }
            ',' if depth == 1 => {
                args.push(arg.trim().to_string());
                arg.clear();
                continue;
            }
            _ => {}
        }
        if depth > 0 { arg.push(*c) } else { name.push(*c) }
    }
    (name, args)
}

fn arguments(p: &Program, n: &Node) -> Vec<String> {
    let mut out = Vec::new();
    fn add(p: &Program, id: Id, out: &mut Vec<String>) {
        let a = p.node(id);
        if a.is("isPack") {
            a.inner.iter().for_each(|c| add(p, *c, out));
        } else if let Some(v) = a.say("value") {
            out.push(v.to_string());
        } else if !a.ty.is_empty() {
            out.push(a.whole_type().to_string());
        } else if let Some(d) = p.referred(a, "decl") {
            // A function or a member of a class: `&EVP_PKEY_free`.
            out.push(format!("&{}", p.node(d).name));
        } else {
            out.push("?".to_string());
        }
    }
    for c in &n.inner {
        if p.node(*c).kind == "TemplateArgument" {
            add(p, *c, &mut out);
        }
    }
    out
}

/// The same type, though one may say less of where its names are from, or leave out the arguments that nobody has to write.
fn same_type(a: &str, b: &str) -> bool {
    let plain = |t: &str| -> String {
        let t = t.trim_end_matches(['U', 'L']);
        let t = &t.replace("(anonymous namespace)::", "");
        let mut out = String::new();
        let mut word = String::new();
        for c in t.chars().chain(['\0']) {
            if c.is_alphanumeric() || c == '_' || c == ':' {
                word.push(c);
                continue;
            }
            out += word.rsplit("::").next().unwrap_or("");
            word.clear();
            if c != ' ' && c != '\0' {
                out.push(c);
            }
        }
        if ["true", "-1", "1"].contains(&out.as_str()) {
            return "1".to_string();
        }
        if out == "false" {
            return "0".to_string();
        }
        out
    };
    let (x, y) = (plain(a), plain(b));
    let (ends_x, ends_y) = (pieces(a), pieces(b));
    let whole = |p: &[(String, Vec<String>)]| p.iter().all(|(n, _)| !n.contains(['*', '&', ' ', '(']));
    if ends_x.len().max(ends_y.len()) > 1 && whole(&ends_x) && whole(&ends_y) {
        // As far as both say in which class they are, it's the same one.
        return ends_x
            .iter()
            .rev()
            .zip(ends_y.iter().rev())
            .all(|((n, p), (m, q))| n == m && p.iter().zip(q).all(|(a, b)| same_type(a, b)));
    }
    x == y || {
        let ((n, xs), (m, ys)) = (split_args(&x), split_args(&y));
        n == m
            && !n.is_empty()
            && (!xs.is_empty() || !ys.is_empty())
            && xs.iter().zip(&ys).all(|(a, b)| same_type(a, b))
            && xs.len().abs_diff(ys.len()) <= 4
            && tail_ok(&x, &y)
    }
}

fn tail_ok(x: &str, y: &str) -> bool {
    let tail = |t: &str| t.rsplit('>').next().unwrap_or("").to_string();
    tail(x) == tail(y)
}

/// Whether an argument is what the library takes when nobody writes one.
fn is_default(a: &str, given: &[String]) -> bool {
    let (name, args) = split_args(a);
    // `template <class _Tp, bool = is_integral<_Tp>::value && !is_same<_Tp, bool>::value> struct __atomic_base`, __atomic/atomic.h:35
    if ["1", "-1", "true"].contains(&a) {
        return true;
    }
    ["allocator", "less", "hash", "equal_to", "default_delete", "char_traits"]
        .iter()
        .any(|d| name.ends_with(d))
        && args.iter().all(|x| {
            given.iter().any(|g| same_type(x, g)) || {
                let (n, inner) = split_args(x);
                n.ends_with("pair")
                    && inner
                        .iter()
                        .all(|i| given.iter().any(|g| same_type(i.trim_start_matches("const "), g)))
            }
        })
}

/// What the steps of a function ask of the program.
impl Program<'_> {
    /// Where a variable of the program or of a class has its value.
    pub fn definition(&self, id: Id) -> Id {
        self.variables.get(&self.node(id).mangled).copied().unwrap_or(id)
    }

    /// Which part of a class a field is. The fields of a union or a class without a name are in it.
    pub fn index_of(&mut self, class: Id, f: Id) -> Result<usize> {
        let class = if is_class(self.node(class)) { class } else { self.parent_class(f)? };
        let at = |p: &Part| matches!(p, Part::Field(x, _) if *x == f);
        self.class(class)?
            .parts
            .iter()
            .position(at)
            .with_context(|| format!("the field `{}`", self.node(f).name))
    }

    pub fn parent_class(&self, id: Id) -> Result<Id> {
        if let Some(class) = self.holder.get(&id) {
            return Ok(self.definition_of(*class));
        }
        let up = self.parent[id as usize];
        let class = self.around(up, is_class).context("the class of a member")?;
        Ok(class)
    }

    /// Whether a function takes the place of one of a base.
    pub fn overrides(&self, f: Id) -> bool {
        self.node(f).inner.iter().any(|c| matches!(self.node(*c).kind.as_str(), "OverrideAttr" | "FinalAttr"))
    }

    /// The constructor with this type. clang writes the type of the call as it writes that of the constructor.
    pub fn constructor(&self, class: Id, wanted: &str) -> Option<Id> {
        let plain = |t: &str| t.split(" noexcept").next().unwrap_or(t).to_string();
        let mut all = Vec::new();
        for c in &self.node(class).inner {
            let n = self.node(*c);
            if n.kind == "CXXConstructorDecl" {
                all.push(*c);
            }
            if n.kind == "FunctionTemplateDecl" {
                all.extend(n.inner.iter().copied().filter(|c| self.node(*c).kind == "CXXConstructorDecl"));
            }
        }
        let same = |c: &&Id| self.node(**c).ty == wanted;
        let has_body = |c: &&Id| self.defined.contains_key(&self.node(**c).mangled);
        let near = |c: &&Id| plain(&self.node(**c).ty) == plain(wanted);
        all.iter()
            .filter(same)
            .find(has_body)
            .or_else(|| all.iter().filter(near).find(has_body))
            .or_else(|| all.iter().find(same))
            .or_else(|| all.iter().find(near))
            .copied()
    }

    /// Where the tables of virtual functions stand in a class: the way to each part that has one.
    pub fn table_places(&mut self, class: Id) -> Result<Vec<Vec<usize>>> {
        let mut out = Vec::new();
        for (i, part) in self.class(class)?.parts.iter().enumerate() {
            match part {
                Part::Table => out.push(vec![]),
                Part::Base(b) => out.extend(self.table_places(*b)?.into_iter().map(|mut p| {
                    p.insert(0, i);
                    p
                })),
                Part::Field(..) => {}
            }
        }
        Ok(out)
    }

    pub fn has_virtual_end(&mut self, class: Id) -> Result<bool> {
        for c in &self.node(class).inner {
            let n = self.node(*c);
            if n.kind == "CXXDestructorDecl" && (n.is("virtual") || self.overrides(*c)) {
                return Ok(true);
            }
        }
        for part in self.class(class)?.parts {
            if let Part::Base(b) = part
                && self.has_virtual_end(b)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub fn is_unnamed_union(&mut self, ty: &Ty) -> bool {
        matches!(ty, Ty::Class(c) if self.node(*c).name.is_empty() && self.node(*c).say("tagUsed") == Some("union"))
    }

    /// The function of a class that takes the place of `f`, with the class that it is a member of: its own, or that of a base.
    pub fn overrider(&mut self, class: Id, f: Id) -> Result<Option<Id>> {
        let given = |t: &str| t.split_once('(').map_or("", |(_, p)| p).replace(" noexcept", "");
        let wanted = self.node(f);
        for c in &self.node(class).inner {
            let n = self.node(*c);
            let is_end = n.kind == "CXXDestructorDecl" && wanted.kind == "CXXDestructorDecl";
            if is_end || n.kind == wanted.kind && n.name == wanted.name && given(&n.ty) == given(&wanted.ty) {
                return Ok(Some(*c));
            }
        }
        for part in self.class(class)?.parts {
            if let Part::Base(b) = part
                && let Some(g) = self.overrider(b, f)?
            {
                return Ok(Some(g));
            }
        }
        Ok(None)
    }

    /// The addresses of the declarations that the field `i` of a lambda stands for in its body.
    pub fn kept_as(&mut self, lambda: Id, i: usize, e: Id) -> Vec<u64> {
        let n = self.node(lambda);
        let tree = self.tree;
        let text = self
            .sources
            .entry(n.file)
            .or_insert_with(|| std::fs::read(&tree.files[n.file as usize]).unwrap_or_default());
        let list = text.get(n.start as usize..).unwrap_or_default();
        let (mut depth, mut words, mut word) = (0, Vec::new(), String::new());
        for b in list {
            match b {
                b'[' | b'(' | b'{' => {
                    depth += 1;
                    if depth == 1 {
                        continue;
                    }
                }
                b']' | b')' | b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                b',' if depth == 1 => {
                    words.push(std::mem::take(&mut word));
                    continue;
                }
                _ => {}
            }
            word.push(*b as char);
        }
        words.push(word);
        let named: Vec<&str> =
            words.iter().map(|w| w.trim()).filter(|w| !w.is_empty() && *w != "&" && *w != "=").collect();
        if let Some(w) = named.get(i)
            && let Some(end) = w.find(['=', '{', '('])
        {
            let name = w[..end].trim().trim_start_matches('&').trim();
            let mut out = Vec::new();
            let mut left = vec![lambda];
            while let Some(id) = left.pop() {
                let n = self.node(id);
                left.extend(&n.inner);
                if let Some(at) = n.refer("referencedDecl")
                    && n.say("referencedDecl") == Some(name)
                    && !self.tree.of.contains_key(&at)
                {
                    out.push(at);
                }
            }
            return out;
        }
        let mut left = vec![e];
        while let Some(id) = left.pop() {
            let n = self.node(id);
            if let Some(at) = n.refer("referencedDecl")
                && n.kind == "DeclRefExpr"
                && !self.tree.of.get(&at).is_some_and(|d| is_function(self.node(*d)))
            {
                return vec![at];
            }
            left.extend(&n.inner);
        }
        vec![]
    }
}
