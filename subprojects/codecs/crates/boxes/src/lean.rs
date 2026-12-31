//! Classes as Lean: the data that `Raster.Sdl` reads by, a definition for each class with its place in the text.

use anyhow::{Context as _, Result, bail, ensure};

use crate::parse::{Argument, Call, Class, Expression, Field, Function, Item, Kind, Member};

/// A class or a function with its section, or the name of its heading.
pub struct Placed {
    pub place: String,
    pub item: Item,
}

/// The definitions for some items, and the list of all classes.
pub fn definitions(all: &[Placed]) -> Result<String> {
    let mut out = String::new();
    let mut classes: Vec<String> = Vec::new();
    let mut functions: Vec<&str> = Vec::new();
    for own in all {
        match &own.item {
            Item::Class(class) => {
                // Several boxes can be one class for the text: the type tells them from each other.
                let is_twice = all
                    .iter()
                    .filter(|other| matches!(&other.item, Item::Class(other) if other.name == class.name))
                    .count()
                    > 1;
                let name = match class.parent.as_ref().and_then(|parent| parent.arguments.first()) {
                    Some(Argument { value: Expression::Code(code), .. }) if is_twice => {
                        format!("{}_{code}", class.name)
                    }
                    _ => class.name.clone(),
                };
                ensure!(!classes.contains(&name), "{}: `{name}` is there twice", own.place);
                let text = definition(class, &name)
                    .with_context(|| format!("{}, class {}", own.place, class.name))?;
                out.push_str(&format!("/-- {} -/\n{text}\n", own.place));
                classes.push(name);
            }
            Item::Function(function) => {
                ensure!(
                    !functions.contains(&&*function.name),
                    "{}: `{}` is there twice",
                    own.place,
                    function.name
                );
                let text = lean_function(function)
                    .with_context(|| format!("{}, function {}", own.place, function.name))?;
                out.push_str(&format!("/-- {} -/\n{text}\n", own.place));
                functions.push(&function.name);
            }
        }
    }
    let list = |names: &[String]| {
        let mut lines = vec![String::new()];
        for name in names {
            let last = lines.last_mut().expect("there is a line");
            if last.len() + name.len() > 150 {
                last.pop();
                lines.push(String::new());
            }
            lines.last_mut().expect("there is a line").push_str(&format!("{name}, "));
        }
        lines.join("\n  ").trim_end_matches(", ").to_string()
    };
    out.push_str(&format!(
        "/-- All classes of the text. -/\ndef classes : List Class := [\n  {}]\n",
        list(&classes)
    ));
    let functions: Vec<String> =
        functions.iter().map(|name| format!("({name:?}, function_{name})")).collect();
    out.push_str(&format!(
        "\n/-- The functions that they call. -/\ndef functions : List (String × (List Int → Option Int)) := [{}]\n",
        list(&functions)
    ));
    Ok(out)
}

fn definition(own: &Class, name: &str) -> Result<String> {
    ensure!(
        own.expandable.is_none() && own.tag.is_none(),
        "a class with a tag or its size before it is not written yet"
    );
    let mut out = format!("def {name} : Class where\n  name := {:?}\n", own.name);
    if !own.parameters.is_empty() {
        let names: Vec<String> = own.parameters.iter().map(|own| format!("{:?}", own.name)).collect();
        out.push_str(&format!("  parameters := [{}]\n", names.join(", ")));
    }
    if let Some(parent) = &own.parent {
        out.push_str(&format!("  parent := some {}\n", call(parent)?));
    }
    out.push_str(&format!("  body := {}\n", members(&with_bits(&own.body), 2, &[])?));
    let mut names = Vec::new();
    names_of(&own.body, &mut names);
    for (field, of) in names {
        out.push_str(&format!(
            "\n/-- `{field}` -/\ndef {name}.{} : Name {of} := ⟨{field:?}⟩\n",
            lean_name(&field)
        ));
    }
    Ok(out)
}

/// What Lean keeps for itself, of the names that fields have.
const TAKEN: [&str; 9] = ["class", "def", "end", "from", "in", "meta", "open", "private", "where"];

fn lean_name(name: &str) -> String {
    if TAKEN.contains(&name) { format!("«{name}»") } else { name.to_string() }
}

/// The names in a class, each once with the type of what stands under it, so that Lean refuses a name that the class does not have. A loop has that of its counter. What is there
/// with several types has the first one, but a number that one version has with a sign is an integer.
fn names_of(all: &[Member], out: &mut Vec<(String, &'static str)>) {
    fn add(out: &mut Vec<(String, &'static str)>, name: &str, of: &'static str) {
        match out.iter_mut().find(|(own, _)| own == name) {
            Some((_, own)) if *own == "Nat" && of == "Int" => *own = of,
            Some(_) => {}
            None => out.push((name.to_string(), of)),
        }
    }
    for own in all {
        match own {
            Member::Field(own) => {
                // A counter in brackets says which one it is, and not how many there are.
                let is_array = own
                    .sizes
                    .iter()
                    .any(|size| !matches!(size, Some(Expression::Name(name)) if name.len() == 1));
                let is_byte = matches!(
                    &own.kind,
                    Kind::Unsigned(Some(Expression::Number(8))) | Kind::Bit(Some(Expression::Number(8)))
                );
                let of = match &own.kind {
                    Kind::Text(_) if !is_array => "ByteArray",
                    _ if is_array => {
                        if is_byte {
                            "ByteArray"
                        } else {
                            "(List Value)"
                        }
                    }
                    Kind::Signed(_) => "Int",
                    Kind::Class(_) => "Value",
                    _ => "Nat",
                };
                let class = if let Kind::Class(own) = &own.kind { own.class.as_str() } else { "" };
                add(out, own.name.as_deref().unwrap_or(class), of);
            }
            Member::If(_, then, other) => {
                names_of(then, out);
                names_of(other, out);
            }
            Member::For { start, step, body, .. } => {
                if let Some((name, _)) = start.as_ref().or(step.as_ref()) {
                    add(out, name, "(List Fields)");
                }
                names_of(body, out);
            }
            Member::While(_, body) | Member::Do(body, _) | Member::Repeat(body, _) => names_of(body, out),
            Member::Switch(_, cases) => cases.iter().for_each(|(_, body)| names_of(body, out)),
            Member::Set(..) | Member::Break | Member::Return(_) => {}
        }
    }
}

/// A function that chooses a number for each of some values, the only ones that the texts have.
fn lean_function(own: &Function) -> Result<String> {
    let [Member::Switch(Expression::Name(subject), cases)] = &own.body[..] else {
        bail!("a function has something else than a `switch`");
    };
    ensure!(
        own.parameters.len() == 1 && own.parameters[0].name == *subject,
        "a function goes by something else than its parameter"
    );
    let mut arms = String::new();
    for (case, body) in cases {
        let (Some(Expression::Number(case)), [Member::Return(Expression::Number(value))]) = (case, &body[..])
        else {
            bail!("a case has something else than a number to give back");
        };
        arms.push_str(&format!("  | [{case}] => some {value}\n"));
    }
    Ok(format!("def function_{} : List Int → Option Int\n{arms}  | _ => none\n", own.name))
}

fn call(own: &Call) -> Result<String> {
    let arguments = own.arguments.iter().map(argument).collect::<Result<Vec<_>>>()?;
    Ok(format!("⟨{:?}, [{}]⟩", own.class, arguments.join(", ")))
}

fn argument(own: &Argument) -> Result<String> {
    let name = own.name.as_ref().map_or("none".to_string(), |name| format!("some {name:?}"));
    Ok(format!("({name}, {})", expression(&own.value)?))
}

fn sign(own: &str) -> Result<&'static str> {
    Ok(match own {
        "+" => "plus",
        "-" => "minus",
        "*" => "times",
        "/" => "over",
        "%" => "rest",
        "&" => "bitAnd",
        "|" => "bitOr",
        "^" => "bitXor",
        "<<" => "left",
        ">>" => "right",
        "==" => "equal",
        "!=" => "notEqual",
        "<" => "less",
        "<=" => "atMost",
        ">" => "more",
        ">=" => "atLeast",
        "&&" => "and",
        "||" => "or",
        _ => bail!("`{own}` is no sign between two numbers"),
    })
}

/// The name of a field of another class: `RegionTrackConfigBox.flags`.
fn path(own: &Expression) -> Result<String> {
    Ok(match own {
        Expression::Name(own) => own.clone(),
        Expression::Member(own, name) => format!("{}.{name}", path(own)?),
        _ => bail!("a field of something that is no name"),
    })
}

fn expression(own: &Expression) -> Result<String> {
    Ok(match own {
        Expression::Number(own) => format!("(.number {own})"),
        Expression::Code(own) => format!("(.code {own:?})"),
        Expression::Name(_) | Expression::Member(..) => format!("(.name {:?})", path(own)?),
        Expression::At(of, place) => format!("(.at_ {:?} {})", path(of)?, expression(place)?),
        Expression::Call(name, arguments) => {
            let arguments = arguments.iter().map(expression).collect::<Result<Vec<_>>>()?;
            format!("(.call {name:?} [{}])", arguments.join(", "))
        }
        Expression::Unary("-", own) => format!("(.negative {})", expression(own)?),
        Expression::Unary("!", own) => format!("(.not {})", expression(own)?),
        Expression::Unary(other, _) => bail!("`{other}` stands before a number"),
        Expression::Binary(between, a, b) => {
            format!("(.two .{} {} {})", sign(between)?, expression(a)?, expression(b)?)
        }
        Expression::Choice(condition, a, b) => {
            format!("(.choice {} {} {})", expression(condition)?, expression(a)?, expression(b)?)
        }
        Expression::List(all) => {
            let all = all.iter().map(expression).collect::<Result<Vec<_>>>()?;
            format!("(.list [{}])", all.join(", "))
        }
        Expression::Words(own) => format!("(.words {own:?})"),
    })
}

fn option(own: Option<&Expression>) -> Result<String> {
    Ok(match own {
        Some(own) => format!("(some {})", expression(own)?),
        None => "none".to_string(),
    })
}

/// Whether a field is only a name for bytes that stand elsewhere: `alpha_item_codec_config[]; // non-parsed variable`.
fn is_name_only(own: &Field) -> bool {
    !own.sizes.is_empty() && own.comment.as_deref().is_some_and(|comment| comment.starts_with("non-parsed"))
}

/// The members without such names and without what is assigned to them, for no bits stand for either. What they mean is said in the text behind the class.
fn with_bits(all: &[Member]) -> Vec<Member> {
    fn names(all: &[Member], out: &mut Vec<String>) {
        for own in all {
            match own {
                Member::Field(field) if is_name_only(field) => out.extend(field.name.clone()),
                Member::If(_, then, other) => {
                    names(then, out);
                    names(other, out);
                }
                _ => {}
            }
        }
    }
    fn keep(all: &[Member], gone: &[String]) -> Vec<Member> {
        all.iter()
            .filter(|own| match own {
                Member::Field(field) => !is_name_only(field),
                Member::Set(name, _) => !gone.contains(name),
                _ => true,
            })
            .map(|own| match own {
                Member::If(condition, then, other) => {
                    Member::If(condition.clone(), keep(then, gone), keep(other, gone))
                }
                other => other.clone(),
            })
            .collect()
    }
    let mut gone = Vec::new();
    names(all, &mut gone);
    keep(all, &gone)
}

fn members(all: &[Member], depth: usize, counters: &[&str]) -> Result<String> {
    if all.is_empty() {
        return Ok("[]".to_string());
    }
    let space = " ".repeat(2 * depth);
    let own = all.iter().map(|own| member(own, depth, counters)).collect::<Result<Vec<_>>>()?;
    Ok(format!("[\n{space}{}]", own.join(&format!(",\n{space}"))))
}

fn kind(own: &Kind) -> Result<String> {
    Ok(match own {
        Kind::Unsigned(Some(width)) | Kind::Bit(Some(width)) => format!("(.unsigned {})", expression(width)?),
        Kind::Bit(None) => "(.unsigned (.number 1))".to_string(),
        Kind::Signed(Some(width)) => format!("(.signed {})", expression(width)?),
        Kind::Unsigned(None) | Kind::Signed(None) => bail!("a number without a width stands for no bits"),
        Kind::Float(width) => format!("(.float {})", expression(width)?),
        Kind::Text(name) => format!("(.text {name:?})"),
        Kind::Class(own) if own.class == "trailing_bits" => ".padding".to_string(),
        Kind::Class(own) => format!("(.class_ {})", call(own)?),
    })
}

/// Whether a field may be missing at the end, as a comment behind it says.
fn is_optional(own: &Field) -> bool {
    let says = own.comment.as_deref().is_some_and(|comment| comment.to_lowercase().starts_with("optional"));
    says || own.words.iter().any(|word| word == "optional")
}

fn member(own: &Member, depth: usize, counters: &[&str]) -> Result<String> {
    let inside = |all: &[Member]| members(all, depth + 1, counters);
    Ok(match own {
        // A name for something that stands elsewhere.
        Member::Field(field)
            if field.comment.as_deref().is_some_and(|comment| comment.starts_with("non-parsed")) =>
        {
            format!(
                ".set {:?} (.words \"no bits\")",
                field.name.as_deref().context("a field without a name")?
            )
        }
        Member::Field(field) => {
            // `reference_type[i]` in a loop over `i` is one of them, as `reference_type[[i]]` says it.
            let is_place = |size: &Option<Expression>| matches!(size, Some(Expression::Name(name)) if name.len() == 1 && counters.contains(&&**name));
            let mut places = field.places.clone();
            let mut sizes = Vec::new();
            for size in &field.sizes {
                if is_place(size) { places.extend(size.clone()) } else { sizes.push(size.as_ref()) }
            }
            ensure!(sizes.len() < 2, "an array of arrays");
            // Of several places the last one tells the values of one loop from each other.
            let name = field.name.clone().unwrap_or_else(|| match &field.kind {
                Kind::Class(own) => own.class.clone(),
                _ => String::new(),
            });
            ensure!(!name.is_empty(), "a field without a name");
            let mut out = format!(".field {{ kind := {}, name := {name:?}", kind(&field.kind)?);
            if let Some(size) = sizes.first() {
                out.push_str(&format!(", size := some {}", option(*size)?));
            }
            if let Some(place) = places.last() {
                out.push_str(&format!(", place := some {}", expression(place)?));
            }
            // A template's value is only what a writer begins with, and a reader takes any value of the two others (ISO/IEC 14496-12, 4.2.4).
            let is_free = field.words.iter().any(|word| word == "template")
                || matches!(&*name, "reserved" | "pre_defined");
            if let Some(value) = field.value.as_ref().filter(|_| !is_free) {
                out.push_str(&format!(", value := some {}", expression(value)?));
            }
            if is_optional(field) {
                out.push_str(", isOptional := true");
            }
            out + " }"
        }
        Member::Set(name, value) => format!(".set {name:?} {}", expression(value)?),
        Member::If(condition, then, other) => {
            format!(".if_ {} {} {}", expression(condition)?, inside(then)?, inside(other)?)
        }
        Member::For { start, goes_on, step, body } => {
            let counter = start
                .as_ref()
                .or(step.as_ref())
                .map(|(name, _)| name.as_str())
                .context("a loop without a counter")?;
            ensure!(step.as_ref().is_none_or(|(name, _)| name == counter), "a loop steps by another counter");
            let within: Vec<&str> = counters.iter().copied().chain([counter]).collect();
            format!(
                ".for_ {counter:?} {} {} {} {}",
                option(start.as_ref().map(|(_, value)| value))?,
                option(goes_on.as_ref())?,
                option(step.as_ref().map(|(_, value)| value))?,
                members(body, depth + 1, &within)?
            )
        }
        Member::While(condition, body) => format!(".while_ {} {}", expression(condition)?, inside(body)?),
        Member::Do(body, condition) => format!(".do_ {} {}", inside(body)?, option(condition.as_ref())?),
        Member::Repeat(body, count) => format!(".repeat_ {} {}", inside(body)?, expression(count)?),
        Member::Switch(subject, cases) => {
            let cases = cases
                .iter()
                .map(|(case, body)| Ok(format!("({}, {})", option(case.as_ref())?, inside(body)?)))
                .collect::<Result<Vec<_>>>()?;
            format!(".switch {} [{}]", expression(subject)?, cases.join(", "))
        }
        Member::Break => ".break_".to_string(),
        Member::Return(_) => bail!("`return` outside of a function"),
    })
}
