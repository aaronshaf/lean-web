//! What a name means where it stands: a class with the arguments of its template, a function, a variable, a constant.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::ast::*;
use crate::source::{Alias, Source};
use crate::token::Place;

/// A type whose names are resolved.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Ty {
    Void,
    Bool,
    /// An integer by its bits, and whether it has a sign.
    Int(u8, bool),
    /// `char`, which strings are made of.
    Char,
    /// `float` and `double`
    Float(u8),
    /// A class of the source.
    Class(Rc<Inst>),
    /// A class that the source only uses: `std::string`, `std::vector<T>`.
    Foreign(Rc<str>, Vec<Arg>),
    /// An enum by its whole name.
    Enum(Rc<str>),
    Pointer(Box<Ty>),
    Reference(Box<Ty>),
    Moved(Box<Ty>),
    Array(Box<Ty>, Option<i128>),
    Function(Box<Ty>, Vec<Ty>),
    Member(Box<Ty>, Box<Ty>),
    /// What nothing here says.
    Auto,
}

/// An argument of a template.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Arg {
    Type(Ty),
    /// A number, or a function by its name.
    Number(i128),
    Function(Rc<str>),
    Pack(Vec<Arg>),
    Other(Rc<str>),
}

/// A class with the arguments of its template, and of those of the classes that it is in.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Inst {
    /// The whole name of the class.
    pub name: Rc<str>,
    /// Its own arguments.
    pub args: Vec<Arg>,
    /// What each name of a parameter stands for in it.
    pub params: BTreeMap<Rc<str>, Arg>,
}

/// Where a name stands.
#[derive(Clone, Debug, Default)]
pub struct Cx {
    /// The namespace or the class.
    pub scope: String,
    /// The class that is around it.
    pub class: Option<Rc<Inst>>,
    /// What the parameters of the template of a function stand for.
    pub params: Rc<BTreeMap<Rc<str>, Arg>>,
    pub file: u32,
}

/// Where each field of a class is, how many bytes all of it takes, and what its address is a multiple of.
type Layout = (Vec<(String, i128)>, i128, i128);

/// What a name means.
#[derive(Clone, Debug)]
pub enum Entity {
    Namespace(String),
    Type(Ty),
    /// Functions of one name, with the class that they are members of.
    Functions(Vec<Rc<Function>>, Option<Rc<Inst>>),
    Variable(Rc<Variable>, Option<Rc<Inst>>),
    /// A constant of an enum.
    Constant(Rc<Enum>, i128),
    Argument(Arg),
}

impl std::fmt::Display for Arg {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Arg::Type(t) => write!(f, "{t}"),
            Arg::Number(n) => write!(f, "{n}"),
            Arg::Function(n) | Arg::Other(n) => f.write_str(n),
            Arg::Pack(items) => f.write_str(&list(items)),
        }
    }
}

fn list(args: &[Arg]) -> String {
    args.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")
}

impl std::fmt::Display for Inst {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.name)?;
        if !self.args.is_empty() {
            write!(f, "<{}>", list(&self.args))?;
        }
        Ok(())
    }
}

impl std::fmt::Display for Ty {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Ty::Void => f.write_str("void"),
            Ty::Bool => f.write_str("bool"),
            Ty::Int(bits, signed) => write!(f, "{}int{bits}_t", if *signed { "" } else { "u" }),
            Ty::Char => f.write_str("char"),
            Ty::Float(32) => f.write_str("float"),
            Ty::Float(_) => f.write_str("double"),
            Ty::Class(inst) => write!(f, "{inst}"),
            Ty::Foreign(name, args) if args.is_empty() => f.write_str(name),
            Ty::Foreign(name, args) => write!(f, "{name}<{}>", list(args)),
            Ty::Enum(name) => f.write_str(name),
            Ty::Pointer(t) => write!(f, "{t}*"),
            Ty::Reference(t) => write!(f, "{t}&"),
            Ty::Moved(t) => write!(f, "{t}&&"),
            Ty::Array(t, None) => write!(f, "{t}[]"),
            Ty::Array(t, Some(n)) => write!(f, "{t}[{n}]"),
            Ty::Function(t, params) => {
                write!(f, "{t}({})", params.iter().map(ToString::to_string).collect::<Vec<_>>().join(", "))
            }
            Ty::Member(class, t) => write!(f, "{t} {class}::*"),
            Ty::Auto => f.write_str("auto"),
        }
    }
}

impl Ty {
    /// The class behind pointers and references.
    pub fn class(&self) -> Option<&Rc<Inst>> {
        match self {
            Ty::Class(inst) => Some(inst),
            Ty::Pointer(t) | Ty::Reference(t) | Ty::Moved(t) => t.class(),
            _ => None,
        }
    }
}

/// What a scope stands in.
pub fn around(scope: &str) -> &str {
    // A class of a template with arguments has `::` in them.
    let mut depth = 0i32;
    let bytes = scope.as_bytes();
    for i in (1..bytes.len()).rev() {
        match bytes[i] {
            b'>' => depth += 1,
            b'<' => depth -= 1,
            b':' if depth == 0 && bytes[i - 1] == b':' => return &scope[..i - 1],
            _ => {}
        }
    }
    ""
}

/// The last part of a whole name.
pub fn last(whole: &str) -> &str {
    let outer = around(whole);
    if outer.is_empty() { whole } else { &whole[outer.len() + 2..] }
}

fn within(scope: &str, name: &str) -> String {
    if scope.is_empty() { name.to_string() } else { format!("{scope}::{name}") }
}

/// The types of C that have a size of their own.
fn built_in(name: &str) -> Option<Ty> {
    Some(match name {
        "void" => Ty::Void,
        "bool" => Ty::Bool,
        "char" => Ty::Char,
        "float" => Ty::Float(32),
        "double" => Ty::Float(64),
        "int8_t" => Ty::Int(8, true),
        "uint8_t" => Ty::Int(8, false),
        "int16_t" => Ty::Int(16, true),
        "uint16_t" | "char16_t" | "in_port_t" | "sa_family_t" => Ty::Int(16, false),
        "int32_t" | "pid_t" | "wchar_t" => Ty::Int(32, true),
        "uint32_t" | "char32_t" | "mode_t" | "uid_t" | "gid_t" | "socklen_t" => Ty::Int(32, false),
        "int64_t" | "ssize_t" | "ptrdiff_t" | "intptr_t" | "off_t" | "time_t" => Ty::Int(64, true),
        "uint64_t" | "size_t" | "uintptr_t" => Ty::Int(64, false),
        "int128_t" => Ty::Int(128, true),
        _ => return None,
    })
}

/// A part of a name whose arguments are resolved where it stands.
#[derive(Clone, Debug)]
pub struct Asked {
    ident: Rc<str>,
    args: Option<Vec<Arg>>,
}

impl Source {
    fn asked(&self, part: &Part, cx: &Cx) -> Asked {
        let args = part.args.as_ref().map(|args| self.arguments(args, cx));
        Asked { ident: part.ident.clone(), args }
    }

    /// The arguments of a template; one that stands for several gives them all.
    pub fn arguments(&self, args: &[Argument], cx: &Cx) -> Vec<Arg> {
        let mut out = Vec::new();
        for arg in args {
            let is_pack = matches!(arg, Argument::Type(Type::Pack(_)));
            match self.argument(arg, cx) {
                Arg::Pack(items) if is_pack => out.extend(items),
                other => out.push(other),
            }
        }
        out
    }

    /// The places where a name is looked for around a scope, the closest first.
    fn outwards(scope: &str) -> Vec<&str> {
        let mut out = vec![scope];
        let mut at = scope;
        while !at.is_empty() {
            at = around(at);
            out.push(at);
        }
        out
    }

    /// What an identifier means where it stands. In front of `::` only what has something in it counts.
    fn first(&self, part: &Asked, cx: &Cx, is_scope: bool) -> Option<Entity> {
        let fits = |found: &Entity| {
            !is_scope || matches!(found, Entity::Namespace(_) | Entity::Type(_) | Entity::Argument(_))
        };
        if let Some(arg) = cx.params.get(&part.ident) {
            return Some(Entity::Argument(arg.clone()));
        }
        if let Some(arg) = cx.class.as_ref().and_then(|c| c.params.get(&part.ident)) {
            return Some(Entity::Argument(arg.clone()));
        }
        for at in Self::outwards(&cx.scope) {
            if let Some(class) = &cx.class
                && *class.name == *at
            {
                if let Some(found) = self.member(class, part, cx).filter(fits) {
                    return Some(found);
                }
                continue;
            }
            if self.classes.contains_key(at)
                && let Some(class) = self.instance(at, vec![], cx)
                && let Some(found) = self.member(&class, part, cx).filter(fits)
            {
                return Some(found);
            }
            if let Some(found) = self.in_namespace(at, part, cx).filter(fits) {
                return Some(found);
            }
        }
        None
    }

    /// Whether a file sees what stands at a place and only its file knows. What a header has is in every file that includes it.
    fn sees(&self, is_local: bool, place: Place, cx: &Cx) -> bool {
        !is_local || place.file == cx.file || !self.mains.contains(&place.file)
    }

    /// What a namespace has under a name.
    fn in_namespace(&self, scope: &str, part: &Asked, cx: &Cx) -> Option<Entity> {
        let whole = within(scope, &part.ident);
        if let Some(found) = self.declared(&whole, part, None, cx) {
            return Some(found);
        }
        if self.namespaces.contains(&whole) {
            return Some(Entity::Namespace(whole));
        }
        let usings = self.usings.get(scope)?;
        for using in usings.iter().filter(|u| self.sees(true, u.place, cx)) {
            let from =
                Cx { scope: around(scope).to_string(), class: None, params: Rc::default(), file: cx.file };
            if using.is_namespace {
                let target = using.target.plain();
                for outer in Self::outwards(scope) {
                    let space = within(outer, &target);
                    if self.namespaces.contains(&space) {
                        let whole = within(&space, &part.ident);
                        if let Some(found) = self.declared(&whole, part, None, cx) {
                            return Some(found);
                        }
                        break;
                    }
                }
            } else if using.target.last() == &*part.ident {
                if let Some(found) = self.entity_with(&using.target, part.args.clone(), &from) {
                    return Some(found);
                }
                // `using std::string`
                if &*using.target.parts[0].ident == "std" {
                    return Some(Entity::Type(Self::foreign(
                        &using.target.plain(),
                        part.args.clone().unwrap_or_default(),
                    )));
                }
            }
        }
        None
    }

    fn foreign(plain: &str, args: Vec<Arg>) -> Ty {
        built_in(plain.strip_prefix("std::").unwrap_or(plain))
            .unwrap_or_else(|| Ty::Foreign(plain.into(), args))
    }

    /// What is declared under a whole name.
    fn declared(&self, whole: &str, part: &Asked, class: Option<&Rc<Inst>>, cx: &Cx) -> Option<Entity> {
        let args = || part.args.clone().unwrap_or_default();
        if let Some(found) = self.functions.get(whole) {
            let visible: Vec<Rc<Function>> =
                found.iter().filter(|f| self.sees(f.is_local, f.place, cx)).cloned().collect();
            if !visible.is_empty() {
                return Some(Entity::Functions(visible, class.cloned()));
            }
        }
        if let Some(v) = self.variables.get(whole).and_then(|v| {
            // The definition, which has a value, before a declaration.
            let visible = || v.iter().filter(|v| self.sees(v.is_local, v.place, cx));
            visible().find(|v| v.init != Init::None).or_else(|| visible().next())
        }) {
            return Some(Entity::Variable(v.clone(), class.cloned()));
        }
        if let Some((e, i)) = self.enum_values.get(whole) {
            return self.enum_value(e, *i).map(|n| Entity::Constant(e.clone(), n));
        }
        if self.classes.contains_key(whole) {
            return self.instance_in(whole, args(), class, cx).map(|c| Entity::Type(Ty::Class(c)));
        }
        if self.enums.contains_key(whole) {
            return Some(Entity::Type(Ty::Enum(whole.into())));
        }
        if let Some(alias) =
            self.aliases.get(whole).and_then(|a| a.iter().find(|a| self.sees(a.is_local, a.place, cx)))
        {
            return Some(Entity::Type(self.alias(alias, args(), class)));
        }
        None
    }

    /// The type that another name stands for.
    fn alias(&self, alias: &Rc<Alias>, args: Vec<Arg>, class: Option<&Rc<Inst>>) -> Ty {
        let params = Self::bind(&alias.template, args);
        let cx = Cx {
            scope: alias.scope.clone(),
            class: class.cloned(),
            params: Rc::new(params),
            file: alias.place.file,
        };
        self.resolve(&alias.ty, &cx)
    }

    /// What the parameters of a template stand for.
    pub fn bind(params: &[TemplateParam], args: Vec<Arg>) -> BTreeMap<Rc<str>, Arg> {
        let mut out = BTreeMap::new();
        let mut args = args.into_iter();
        for param in params {
            let value = if param.is_pack { Some(Arg::Pack(args.by_ref().collect())) } else { args.next() };
            if let (Some(name), Some(value)) = (&param.name, value) {
                out.insert(name.clone(), value);
            }
        }
        out
    }

    /// A class by its whole name with these arguments.
    pub fn instance(&self, whole: &str, args: Vec<Arg>, cx: &Cx) -> Option<Rc<Inst>> {
        self.instance_in(whole, args, None, cx)
    }

    fn instance_in(
        &self,
        whole: &str,
        mut args: Vec<Arg>,
        outer: Option<&Rc<Inst>>,
        cx: &Cx,
    ) -> Option<Rc<Inst>> {
        let classes = self.classes.get(whole)?;
        let class = classes.iter().find(|c| c.place.file == cx.file).or_else(|| classes.last())?;
        // What is not given has its default.
        let mut params = outer.map_or_else(BTreeMap::new, |o| o.params.clone());
        for param in class.template.iter().skip(args.len()) {
            if param.is_pack {
                break;
            }
            let Some(default) = &param.default else { break };
            let mut known = params.clone();
            known.extend(Self::bind(&class.template, args.clone()));
            let cx = Cx {
                scope: class.scope.clone(),
                class: None,
                params: Rc::new(known),
                file: class.place.file,
            };
            args.push(self.argument(default, &cx));
        }
        params.extend(Self::bind(&class.template, args.clone()));
        Some(Rc::new(Inst { name: whole.into(), args, params }))
    }

    /// The definition of a class.
    pub fn definition(&self, inst: &Inst) -> Option<&Rc<Class>> {
        if !inst.args.is_empty() {
            // One that is defined for these arguments alone.
            let short: Vec<String> = inst.args.iter().map(|a| last(&a.to_string()).to_string()).collect();
            let own = format!("{}<{}>", inst.name, short.join(", "));
            if let Some(found) = self.classes.get(&own) {
                return found.last();
            }
        }
        self.classes.get(&*inst.name)?.last()
    }

    /// Where the members of a class are written.
    pub fn inside(&self, inst: &Rc<Inst>) -> Cx {
        let file = self.definition(inst).map_or(0, |c| c.place.file);
        Cx { scope: inst.name.to_string(), class: Some(inst.clone()), params: Rc::default(), file }
    }

    /// The classes that a class is made from.
    pub fn bases(&self, inst: &Rc<Inst>) -> Vec<Rc<Inst>> {
        let Some(class) = self.definition(inst) else { return vec![] };
        // A base is written outside of the class, with the names of its parameters.
        let cx = Cx {
            scope: class.scope.clone(),
            class: None,
            params: Rc::new(inst.params.clone()),
            file: class.place.file,
        };
        let is_other = |base: &Rc<Inst>| base.name != inst.name || base.args != inst.args;
        class.bases.iter().filter_map(|b| self.resolve(b, &cx).class().cloned()).filter(is_other).collect()
    }

    /// A member of a class or of what it is made from.
    fn member(&self, inst: &Rc<Inst>, part: &Asked, cx: &Cx) -> Option<Entity> {
        self.member_at(inst, part, cx, 0)
    }

    fn member_at(&self, inst: &Rc<Inst>, part: &Asked, cx: &Cx, depth: usize) -> Option<Entity> {
        // A class has its own name in it, with the arguments that it has where none are written.
        if *last(&inst.name) == *part.ident {
            return Some(Entity::Type(Ty::Class(match part.args.clone() {
                Some(args) => self.instance(&inst.name, args, cx)?,
                None => inst.clone(),
            })));
        }
        let written = self.definition(inst).map_or(&*inst.name, |c| c.name.as_str());
        let whole = within(written, &part.ident);
        if let Some(found) = self.declared(&whole, part, Some(inst), cx) {
            return Some(found);
        }
        if depth > 16 {
            return None;
        }
        self.bases(inst).iter().find_map(|base| self.member_at(base, part, cx, depth + 1))
    }

    /// What a name means where it stands.
    pub fn entity(&self, name: &Name, cx: &Cx) -> Option<Entity> {
        let args = name.args().map(|args| self.arguments(args, cx));
        self.entity_with(name, args, cx)
    }

    /// The same, with other arguments for the last part.
    fn entity_with(&self, name: &Name, args: Option<Vec<Arg>>, cx: &Cx) -> Option<Entity> {
        let n = name.parts.len();
        let part = |i: usize| match i + 1 == n {
            true => Asked { ident: name.parts[i].ident.clone(), args: args.clone() },
            false => self.asked(&name.parts[i], cx),
        };
        let first = part(0);
        let mut found =
            if name.global { self.in_namespace("", &first, cx)? } else { self.first(&first, cx, n > 1)? };
        for i in 1..n {
            let part = &part(i);
            found = match found {
                Entity::Namespace(space) => self.in_namespace(&space, part, cx)?,
                Entity::Type(Ty::Class(inst)) | Entity::Argument(Arg::Type(Ty::Class(inst))) => {
                    self.member(&inst, part, cx)?
                }
                Entity::Type(Ty::Enum(e)) | Entity::Argument(Arg::Type(Ty::Enum(e))) => {
                    let (e, i) = self.enum_values.get(&within(&e, &part.ident))?;
                    Entity::Constant(e.clone(), self.enum_value(e, *i)?)
                }
                _ => return None,
            };
        }
        Some(found)
    }

    /// The value of a constant of an enum.
    fn enum_value(&self, e: &Rc<Enum>, index: usize) -> Option<i128> {
        let cx = Cx { scope: e.name.clone(), class: None, params: Rc::default(), file: e.place.file };
        let mut n = 0;
        // From the last one that says its value.
        let from = e.values[..=index].iter().rposition(|v| v.1.is_some());
        if let Some(i) = from
            && let Some(given) = &e.values[i].1
        {
            n = self.guarded(|| self.number(given, &cx))?;
        }
        Some(n + (index - from.unwrap_or(0)) as i128)
    }

    /// Asks for something that may need itself, which then has no answer.
    fn guarded<T>(&self, ask: impl FnOnce() -> Option<T>) -> Option<T> {
        if self.asked.get() > 60 {
            return None;
        }
        self.asked.set(self.asked.get() + 1);
        let found = ask();
        self.asked.set(self.asked.get() - 1);
        found
    }

    pub fn argument(&self, arg: &Argument, cx: &Cx) -> Arg {
        match arg {
            // `X<kSize>` reads as a type first.
            Argument::Type(Type::Named(name)) => match self.entity(name, cx) {
                Some(Entity::Argument(arg)) => arg,
                Some(Entity::Constant(_, n)) => Arg::Number(n),
                Some(Entity::Functions(f, inst)) => {
                    Arg::Function(self.function_name(&f[0], inst.as_ref()).as_str().into())
                }
                Some(Entity::Variable(v, _)) => match self.variable_number(&v) {
                    Some(n) => Arg::Number(n),
                    None => Arg::Other(v.name.as_str().into()),
                },
                _ => Arg::Type(self.resolve(&Type::Named(name.clone()), cx)),
            },
            Argument::Type(Type::Pack(inner)) => {
                match self.argument(&Argument::Type((**inner).clone()), cx) {
                    Arg::Pack(items) => Arg::Pack(items),
                    other => other,
                }
            }
            Argument::Type(t) => Arg::Type(self.resolve(t, cx)),
            Argument::Expr(e) => {
                let inner = match &e.kind {
                    ExprKind::Unary("&", inner) => inner,
                    _ => e,
                };
                if let ExprKind::Name(name) = &inner.kind {
                    return self.argument(&Argument::Type(Type::Named(name.clone())), cx);
                }
                self.number(e, cx).map_or_else(|| Arg::Other(e.to_string().as_str().into()), Arg::Number)
            }
        }
    }

    /// The whole name of a function with the arguments of the class that it is in.
    pub fn function_name(&self, f: &Function, inst: Option<&Rc<Inst>>) -> String {
        match inst {
            Some(inst) if !inst.args.is_empty() => format!("{inst}::{}", last(&f.name)),
            _ => f.name.clone(),
        }
    }

    pub fn resolve(&self, ty: &Type, cx: &Cx) -> Ty {
        let of = |t: &Type| Box::new(self.resolve(t, cx));
        match ty {
            Type::Named(name) => {
                if name.parts.len() == 1
                    && let Some(ty) = built_in(name.last())
                {
                    return ty;
                }
                if let Some(ty) = self.made_of_type(name, cx) {
                    return ty;
                }
                match self.guarded(|| self.entity(name, cx)) {
                    Some(Entity::Type(ty) | Entity::Argument(Arg::Type(ty))) => ty,
                    _ => Self::foreign(
                        &name.plain(),
                        name.args().map_or(vec![], |args| self.arguments(args, cx)),
                    ),
                }
            }
            // Whether something may change is the compiler's to check.
            Type::Const(t) => *of(t),
            Type::Pointer(t) => Ty::Pointer(of(t)),
            Type::Reference(t) => match *of(t) {
                Ty::Reference(t) | Ty::Moved(t) => Ty::Reference(t),
                t => Ty::Reference(Box::new(t)),
            },
            Type::Moved(t) => match *of(t) {
                Ty::Reference(t) => Ty::Reference(t),
                Ty::Moved(t) => Ty::Moved(t),
                t => Ty::Moved(Box::new(t)),
            },
            Type::Array(t, n) => Ty::Array(of(t), n.as_ref().and_then(|n| self.number(n, cx))),
            Type::Function(t, params) => {
                Ty::Function(of(t), params.iter().map(|p| self.resolve(&p.ty, cx)).collect())
            }
            Type::Member(class, t) => Ty::Member(of(&Type::Named(class.clone())), of(t)),
            Type::Auto | Type::Decltype(_) => Ty::Auto,
            Type::Pack(t) => *of(t),
            Type::Known(t) => (**t).clone(),
        }
    }

    /// The types that the library makes of others: `std::remove_reference<T>::type`, `std::decay_t<T>`.
    fn made_of_type(&self, name: &Name, cx: &Cx) -> Option<Ty> {
        if name.parts.len() < 2 || &*name.parts[0].ident != "std" {
            return None;
        }
        let part = &name.parts[1];
        let how =
            part.ident.strip_suffix("_t").or_else(|| (name.last() == "type").then_some(&*part.ident))?;
        let args = self.arguments(part.args.as_ref()?, cx);
        let first = match args.first()? {
            Arg::Type(t) => t.clone(),
            Arg::Number(n) => {
                // `std::conditional_t<c, A, B>`
                return match (how, args.get(if *n != 0 { 1 } else { 2 })?) {
                    ("conditional", Arg::Type(t)) => Some(t.clone()),
                    ("enable_if", _) => Some(
                        args.get(1)
                            .map_or(Ty::Void, |a| if let Arg::Type(t) = a { t.clone() } else { Ty::Void }),
                    ),
                    _ => None,
                };
            }
            _ => return None,
        };
        let referred = |t: Ty| match t {
            Ty::Reference(t) | Ty::Moved(t) => *t,
            t => t,
        };
        Some(match how {
            "remove_reference" | "remove_cvref" => referred(first),
            "remove_const" | "remove_cv" | "add_const" | "type_identity" => first,
            "decay" => match referred(first) {
                Ty::Array(t, _) => Ty::Pointer(t),
                t => t,
            },
            "remove_pointer" => match first {
                Ty::Pointer(t) => *t,
                t => t,
            },
            "remove_extent" => match first {
                Ty::Array(t, _) => *t,
                t => t,
            },
            "add_pointer" => Ty::Pointer(Box::new(referred(first))),
            "make_unsigned" => match first {
                Ty::Int(bits, _) => Ty::Int(bits, false),
                Ty::Char => Ty::Int(8, false),
                t => t,
            },
            "make_signed" => match first {
                Ty::Int(bits, _) => Ty::Int(bits, true),
                t => t,
            },
            "underlying_type" => match &first {
                Ty::Enum(e) => {
                    let e = self.enums.get(&**e)?.last()?;
                    let cx = Cx { scope: e.scope.clone(), file: e.place.file, ..Cx::default() };
                    e.ty.as_ref().map_or(Ty::Int(32, true), |t| self.resolve(t, &cx))
                }
                _ => return None,
            },
            _ => return None,
        })
    }

    /// What the library says about a type: `std::is_same_v<T, U>`, `std::is_same<T, U>::value`.
    fn said_of_type(&self, name: &Name, cx: &Cx) -> Option<bool> {
        if name.parts.len() < 2 || &*name.parts[0].ident != "std" {
            return None;
        }
        let part = &name.parts[1];
        let how =
            part.ident.strip_suffix("_v").or_else(|| (name.last() == "value").then_some(&*part.ident))?;
        let args = self.arguments(part.args.as_ref()?, cx);
        let types: Vec<&Ty> =
            args.iter().filter_map(|a| if let Arg::Type(t) = a { Some(t) } else { None }).collect();
        let is_whole = |t: &Ty| matches!(t, Ty::Int(..) | Ty::Char | Ty::Bool);
        let is_number = |t: &Ty| is_whole(t) || matches!(t, Ty::Float(_));
        Some(match (how, &types[..]) {
            ("is_same", [a, b]) => a == b,
            ("is_void", [t]) => **t == Ty::Void,
            ("is_integral", [t]) => is_whole(t),
            ("is_floating_point", [t]) => matches!(t, Ty::Float(_)),
            ("is_arithmetic", [t]) => is_number(t),
            ("is_enum", [t]) => matches!(t, Ty::Enum(_)),
            ("is_pointer", [t]) => matches!(t, Ty::Pointer(_)),
            ("is_reference", [t]) => matches!(t, Ty::Reference(_) | Ty::Moved(_)),
            ("is_lvalue_reference", [t]) => matches!(t, Ty::Reference(_)),
            ("is_array", [t]) => matches!(t, Ty::Array(..)),
            ("is_scalar", [t]) => is_number(t) || matches!(t, Ty::Enum(_) | Ty::Pointer(_)),
            ("is_unsigned", [t]) => matches!(t, Ty::Int(_, false) | Ty::Bool),
            ("is_signed", [t]) => matches!(t, Ty::Int(_, true) | Ty::Float(_) | Ty::Char),
            ("is_base_of", [a, b]) => {
                let (Ty::Class(a), Ty::Class(b)) = (a, b) else { return Some(false) };
                let mut open = vec![b.clone()];
                while let Some(at) = open.pop() {
                    if at == *a {
                        return Some(true);
                    }
                    open.extend(self.bases(&at));
                }
                false
            }
            _ => return None,
        })
    }

    /// The value of a variable that is a constant number.
    pub fn variable_number(&self, v: &Variable) -> Option<i128> {
        let e = match &v.init {
            Init::Value(e) => e,
            Init::List(Expr { kind: ExprKind::List(items), .. }) if items.len() == 1 => &items[0].1,
            _ => return None,
        };
        let class = self
            .classes
            .contains_key(&v.scope)
            .then(|| self.instance(&v.scope, vec![], &Cx::default()))
            .flatten();
        let cx = Cx { scope: v.scope.clone(), class, params: Rc::default(), file: v.place.file };
        self.guarded(|| self.number(e, &cx))
    }

    /// The value of an expression that is a constant number.
    pub fn number(&self, e: &Expr, cx: &Cx) -> Option<i128> {
        let of = |e: &Expr| self.number(e, cx);
        Some(match &e.kind {
            ExprKind::Int(n, _) => *n,
            ExprKind::Char(c) => i128::from(*c),
            ExprKind::Bool(b) => i128::from(*b),
            ExprKind::Cast(_, _, e) => of(e)?,
            ExprKind::Construct(_, args) if args.len() == 1 => of(&args[0])?,
            ExprKind::List(items) if items.len() == 1 => of(&items[0].1)?,
            ExprKind::Unary("-", e) => -of(e)?,
            ExprKind::Unary("~", e) => !of(e)?,
            ExprKind::Unary("!", e) => i128::from(of(e)? == 0),
            ExprKind::Conditional(c, a, b) => of(if of(c)? != 0 { a } else { b })?,
            ExprKind::Binary(op, a, b) => {
                let a = of(a)?;
                // What is not asked need not be known.
                match (*op, a) {
                    ("&&", 0) => return Some(0),
                    ("||", n) if n != 0 => return Some(1),
                    _ => {}
                }
                let b = of(b)?;
                match *op {
                    "+" => a + b,
                    "-" => a - b,
                    "*" => a * b,
                    "/" => a.checked_div(b)?,
                    "%" => a.checked_rem(b)?,
                    "<<" => a << b,
                    ">>" => a >> b,
                    "|" => a | b,
                    "&" => a & b,
                    "^" => a ^ b,
                    "==" => i128::from(a == b),
                    "!=" => i128::from(a != b),
                    "<" => i128::from(a < b),
                    ">" => i128::from(a > b),
                    "<=" => i128::from(a <= b),
                    ">=" => i128::from(a >= b),
                    "&&" | "||" => i128::from(b != 0),
                    _ => return None,
                }
            }
            ExprKind::SizeofType(t) => self.size(&self.resolve(t, cx))?.0,
            // `sizeof(StringDecoder)` reads as a name.
            ExprKind::Sizeof(e) => match &e.kind {
                // `sizeof...(Args)`
                ExprKind::Expand(pack) => match &pack.kind {
                    ExprKind::Name(name) => match self.entity(name, cx)? {
                        Entity::Argument(Arg::Pack(items)) => items.len() as i128,
                        _ => return None,
                    },
                    _ => return None,
                },
                ExprKind::Name(name) => match self.entity(name, cx)? {
                    Entity::Type(ty) => self.size(&ty)?.0,
                    _ => return None,
                },
                _ => return None,
            },
            ExprKind::Call(callee, args) => return self.number_of_call(callee, args, cx),
            ExprKind::Name(name) if self.said_of_type(name, cx).is_some() => {
                i128::from(self.said_of_type(name, cx)?)
            }
            ExprKind::Name(name) => match self.entity(name, cx)? {
                Entity::Constant(_, n) | Entity::Argument(Arg::Number(n)) => n,
                Entity::Variable(v, _) => self.variable_number(&v)?,
                _ => return None,
            },
            _ => return None,
        })
    }

    /// The few functions that constants are made with.
    fn number_of_call(&self, callee: &Expr, args: &[Expr], cx: &Cx) -> Option<i128> {
        let ExprKind::Name(name) = &callee.kind else { return None };
        match (name.last(), args) {
            // `offsetof(session_js_fields, bitfield)`
            ("__builtin_offsetof", [class, Expr { kind: ExprKind::Name(field), .. }]) => {
                let ty = match &class.kind {
                    ExprKind::Name(class) => Type::Named(class.clone()),
                    ExprKind::Type(ty) => ty.clone(),
                    _ => return None,
                };
                let Ty::Class(inst) = self.resolve(&ty, cx) else { return None };
                self.layout(&inst)?.0.into_iter().find(|(n, _)| n == field.last()).map(|(_, at)| at)
            }
            // `std::numeric_limits<uint32_t>::max()`
            // `std::min({a, b})`
            ("max" | "min", [Expr { kind: ExprKind::List(items), .. }]) => {
                let all = items.iter().map(|(_, e)| self.number(e, cx)).collect::<Option<Vec<_>>>()?;
                if name.last() == "max" { all.into_iter().max() } else { all.into_iter().min() }
            }
            ("max" | "min", [])
                if name.parts.len() > 1 && &*name.parts[name.parts.len() - 2].ident == "numeric_limits" =>
            {
                let args = name.parts[name.parts.len() - 2].args.as_ref()?;
                match (self.arguments(args, cx).into_iter().next()?, name.last()) {
                    (Arg::Type(Ty::Int(bits, true)), "max") => Some((1 << (bits - 1)) - 1),
                    (Arg::Type(Ty::Int(bits, true)), _) => Some(-(1 << (bits - 1))),
                    (Arg::Type(Ty::Int(bits, false)), "max") => Some((1 << bits) - 1),
                    (Arg::Type(Ty::Int(_, false)), _) => Some(0),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The bytes that a value of a type takes, and what its address is a multiple of.
    pub fn size(&self, ty: &Ty) -> Option<(i128, i128)> {
        Some(match ty {
            Ty::Bool | Ty::Char => (1, 1),
            Ty::Int(bits, _) | Ty::Float(bits) => (i128::from(bits / 8), i128::from(bits / 8)),
            Ty::Pointer(_) | Ty::Function(..) => (8, 8),
            Ty::Array(of, Some(n)) => {
                let (size, align) = self.size(of)?;
                (size * n, align)
            }
            Ty::Enum(name) => {
                let e = self.enums.get(&**name)?.last()?;
                let cx = Cx { scope: e.scope.clone(), file: e.place.file, ..Cx::default() };
                match &e.ty {
                    Some(ty) => self.size(&self.resolve(ty, &cx))?,
                    None => (4, 4),
                }
            }
            Ty::Class(inst) => {
                let (_, size, align) = self.layout(inst)?;
                (size, align)
            }
            _ => return None,
        })
    }

    /// Where the fields of a class are, its size, and what its address is a multiple of. Only of a class without bases and virtual functions.
    fn layout(&self, inst: &Rc<Inst>) -> Option<Layout> {
        let class = self.definition(inst)?;
        if !class.bases.is_empty() {
            return None;
        }
        let cx = self.inside(inst);
        let (mut at, mut most, mut places) = (0, 1, Vec::new());
        for field in &class.fields {
            let (size, align) = self.size(&self.resolve(&field.ty, &cx))?;
            at = (at + align - 1) / align * align;
            places.push((last(&field.name).to_string(), at));
            at += size;
            most = most.max(align);
        }
        Some((places, (at + most - 1) / most * most, most))
    }

    /// Where the body of a function is written, with these arguments for the parameters of its template.
    pub fn body_of(&self, f: &Function, inst: Option<&Rc<Inst>>, args: Vec<Arg>) -> Cx {
        // The class that it is a member of, or a class that has the function from a base.
        let class = inst.cloned().or_else(|| {
            self.instance(f.class.as_deref()?, vec![], &Cx { file: f.place.file, ..Cx::default() })
        });
        let scope = f.class.clone().unwrap_or_else(|| f.scope.clone());
        let mut params = Self::of_class(f, class.as_ref());
        params.extend(Self::bind(&f.template, args));
        Cx { scope, class, params: Rc::new(params), file: f.place.file }
    }

    /// What a definition outside of its class calls the arguments of that.
    fn of_class(f: &Function, class: Option<&Rc<Inst>>) -> BTreeMap<Rc<str>, Arg> {
        let mut out = BTreeMap::new();
        let Some(class) = class else { return out };
        for (i, arg) in f.class_args.iter().enumerate() {
            match arg {
                Argument::Type(Type::Named(name)) if name.parts.len() == 1 => {
                    out.extend(class.args.get(i).map(|a| (name.last().into(), a.clone())));
                }
                Argument::Type(Type::Pack(t)) => {
                    if let Type::Named(name) = &**t {
                        out.insert(
                            name.last().into(),
                            Arg::Pack(class.args.get(i..).unwrap_or_default().to_vec()),
                        );
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// The same, where what is not written follows from the types of what the function is called with.
    pub fn body_for(
        &self,
        f: &Function,
        inst: Option<&Rc<Inst>>,
        args: Vec<Arg>,
        given: &[Option<Ty>],
    ) -> Cx {
        let mut cx = self.body_of(f, inst, args.clone());
        if args.len() >= f.template.len() {
            return cx;
        }
        // Parameters that are written stay as they are; a pack of nothing is one that is not known yet.
        let mut known = Self::of_class(f, cx.class.as_ref());
        known.extend(Self::bind(&f.template[..args.len()], args));
        for (i, param) in f.params.iter().enumerate() {
            // `Args&&... args` takes all that are left, each with a type of its own.
            if let Type::Pack(written) = &param.ty {
                let mut all: BTreeMap<Rc<str>, Vec<Arg>> = BTreeMap::new();
                for ty in given.iter().skip(i).flatten() {
                    let mut one = BTreeMap::new();
                    Self::deduce(&f.template, written, ty, &mut one);
                    one.into_iter().for_each(|(name, arg)| all.entry(name).or_default().push(arg));
                }
                for param in f.template.iter().filter(|p| p.is_pack) {
                    let Some(name) = &param.name else { continue };
                    known
                        .entry(name.clone())
                        .or_insert_with(|| Arg::Pack(all.remove(name).unwrap_or_default()));
                }
                break;
            }
            if let Some(Some(ty)) = given.get(i) {
                Self::deduce(&f.template, &param.ty, ty, &mut known);
            }
        }
        cx.params = Rc::new(known);
        cx
    }

    /// The type of a function.
    pub fn type_of(&self, f: &Function, inst: Option<&Rc<Inst>>) -> Ty {
        let cx = self.body_of(f, inst, vec![]);
        let ret = f.ret.as_ref().map_or(Ty::Void, |t| self.resolve(t, &cx));
        Ty::Function(Box::new(ret), f.params.iter().map(|p| self.resolve(&p.ty, &cx)).collect())
    }

    /// Finds what the parameters of a template are, from a type that is written with them and the type that it is.
    pub fn deduce(params: &[TemplateParam], written: &Type, ty: &Ty, known: &mut BTreeMap<Rc<str>, Arg>) {
        let is_param = |t: &Type| match t {
            Type::Named(name) if name.parts.len() == 1 && !name.global && name.args().is_none() => {
                params.iter().find(|p| p.name.as_deref() == Some(name.last())).and_then(|p| p.name.clone())
            }
            _ => None,
        };
        match (written, ty) {
            (Type::Const(t), _) => Self::deduce(params, t, ty, known),
            (Type::Reference(t) | Type::Moved(t), Ty::Reference(u) | Ty::Moved(u)) => {
                Self::deduce(params, t, u, known)
            }
            (Type::Reference(t) | Type::Moved(t), _) => Self::deduce(params, t, ty, known),
            (_, Ty::Reference(u) | Ty::Moved(u)) => Self::deduce(params, written, u, known),
            (Type::Pointer(t), Ty::Pointer(u) | Ty::Array(u, _)) => Self::deduce(params, t, u, known),
            // A function is given as a pointer to it.
            (Type::Pointer(t), Ty::Function(..)) => Self::deduce(params, t, ty, known),
            (Type::Array(t, _), Ty::Array(u, _)) => Self::deduce(params, t, u, known),
            (Type::Function(ret, written), Ty::Function(given_ret, given)) => {
                Self::deduce(params, ret, given_ret, known);
                for (i, param) in written.iter().enumerate() {
                    match &param.ty {
                        Type::Pack(t) => {
                            if let Some(name) = is_param(t) {
                                let rest = given.iter().skip(i).cloned().map(Arg::Type).collect();
                                known.insert(name, Arg::Pack(rest));
                            }
                        }
                        t => {
                            if let Some(ty) = given.get(i) {
                                Self::deduce(params, t, ty, known);
                            }
                        }
                    }
                }
            }
            (Type::Named(name), _) => {
                if let Some(name) = is_param(written) {
                    known.entry(name).or_insert_with(|| Arg::Type(ty.clone()));
                    return;
                }
                let args = match ty {
                    Ty::Class(inst) => &inst.args,
                    Ty::Foreign(_, args) => args,
                    _ => return,
                };
                for (written, arg) in name.args().into_iter().flatten().zip(args) {
                    match (written, arg) {
                        (Argument::Type(t), Arg::Type(u)) => Self::deduce(params, t, u, known),
                        // `kSize` of `Buffer<T, kSize>` reads as a type.
                        (Argument::Type(t), arg) => {
                            if let Some(name) = is_param(t) {
                                known.entry(name).or_insert_with(|| arg.clone());
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
}
