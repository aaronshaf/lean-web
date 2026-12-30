//! What the generated Lean has written out. The constants that a standard names, `msPerDay = *86400000*<sub>𝔽</sub> = msPerHour ×
//! 𝔽(HoursPerDay)` (§21.4.1.2), are their values there. So are the values in a column of a table, and a Record of which every field has
//! the same value has its fields.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};

use crate::edition::Transcribed;
use crate::file::{Header, Item, Members};
use crate::lean::literal;
use crate::phrase::Looked;
use crate::program::alg_id;
use crate::term::{Line, SEVERAL, Term};

#[derive(Default)]
pub struct Constants {
    /// Each constant with its value, a number that is written out.
    values: BTreeMap<String, Term>,
    /// The cells of each column, by the id of the table and the heading.
    columns: BTreeMap<(String, String), Vec<Term>>,
    /// The heading of each column, by the id of the table and the number that the column has in the text.
    headings: BTreeMap<(String, usize), String>,
    /// The fields of each Record that a table lists.
    fields: BTreeMap<String, Vec<Term>>,
    /// The steps that create a function of each kind that has no name of its own, by the clause that says what it does.
    functions: BTreeMap<String, Term>,
}

fn record(of: &str, fields: Vec<(String, Term)>) -> Term {
    let field = |(name, value): (String, Term)| Term::node("init", vec![Term::word(name), value]);
    Term::node("record", vec![Term::word(of), Term::List(fields.into_iter().map(field).collect())])
}

/// The call that creates a function of a kind that sentences describe: “a new Collator compare function” (ECMA-402 §10.3.3).
fn created(header: &Header) -> Result<Term> {
    let fact = |name: &str| header.fact(name).with_context(|| format!("{} has no {name}", header.name));
    let length = Term::node("math", vec![fact("length")?[0].parts()[0].clone()]);
    let args = vec![
        Term::node("algorithm", vec![Term::word(alg_id(header)?)]),
        length,
        Term::node("string", vec![Term::word("")]),
        Term::node("list", vec![Term::List(vec![fact("anonymousFunction")?[1].clone()])]),
    ];
    Ok(Term::node("call", vec![Term::word("CreateBuiltinFunction"), Term::List(args)]))
}

/// What a term with one name names.
fn named(term: &Term) -> String {
    term.parts().first().map(Term::text).unwrap_or_default().to_string()
}

/// What each constant is equal to: its value, and how the text calculates it.
type Definitions<'a> = BTreeMap<&'a str, &'a [Term]>;

/// A number, as a fraction, and whether it is a Number of the language or a mathematical value.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Value {
    is_number: bool,
    over: i128,
    under: i128,
}

impl Value {
    fn new(is_number: bool, over: i128, under: i128) -> Value {
        let (mut a, mut b) = (over.abs(), under.abs());
        while b != 0 {
            (a, b) = (b, a % b);
        }
        Value { is_number, over: over / a.max(1), under: under / a.max(1) }
    }

    /// `86400000`, `8.64`
    fn read(is_number: bool, text: &str) -> Result<Value> {
        let (whole, part) = text.split_once('.').unwrap_or((text, ""));
        let digits = format!("{whole}{part}").parse().with_context(|| format!("not a number: {text}"))?;
        let under = 10_i128.checked_pow(part.len().try_into()?).context("too small a constant")?;
        Ok(Value::new(is_number, digits, under))
    }

    /// As a term, when it is whole.
    fn term(self) -> Result<Term> {
        ensure!(self.under == 1, "{}/{} is not whole", self.over, self.under);
        let kind = if self.is_number { "number" } else { "math" };
        Ok(Term::node(kind, vec![Term::word(self.over.to_string())]))
    }
}

impl std::fmt::Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let under = if self.under == 1 { String::new() } else { format!("/{}", self.under) };
        write!(f, "{}{under}", self.over)
    }
}

impl Constants {
    /// The constants that the parts define. A definition that has more than the value has to give it:
    /// 86400000 is msPerHour × HoursPerDay. `looked` are the tables that steps look something up in.
    pub fn of(parts: &[Transcribed], looked: &[Looked]) -> Result<Constants> {
        let mut definitions = Definitions::new();
        for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
            let Item::Constants(facts) = item else { continue };
            for fact in facts {
                let [name, equal @ ..] = fact.parts()[1].parts() else { bail!("not a constant: {fact:?}") };
                let name = name.parts().first().map(Term::text).context("a constant without a name")?;
                ensure!(definitions.insert(name, equal).is_none(), "{name} is defined twice");
            }
        }
        let mut out = Constants::default();
        for name in definitions.keys() {
            out.define(name, &definitions, &mut Vec::new())?;
        }
        for clause in parts.iter().flat_map(|part| &part.clauses) {
            let headers = clause.items.iter().filter_map(|item| match item {
                Item::Algorithm(header, _) if header.is_in_sentences() => Some(header),
                _ => None,
            });
            for header in headers {
                out.functions.insert(clause.id.clone(), created(header)?);
            }
        }
        for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
            for (i, heading) in item.table().into_iter().flat_map(|t| t.columns.iter().enumerate()) {
                let table = item.table().expect("just seen");
                let cells = table.rows.iter().map(|row| out.cell(&row.parts()[i])).collect::<Result<_>>()?;
                out.columns.insert((table.id.clone(), heading.clone()), cells);
                let looked = looked.iter().find(|looked| looked.id == table.id);
                let number = looked.map_or(Some(i), |looked| looked.columns.get(i).copied());
                let number =
                    number.with_context(|| format!("{} has more columns than are looked up", table.id))?;
                out.headings.insert((table.id.clone(), number + 1), heading.clone());
            }
            if let Item::Members(Members { kind: "fields", of, all, .. }) = item {
                let names = all.iter().map(|member| member.parts()[0].parts()[0].clone());
                out.fields.entry(of.clone()).or_default().extend(names);
            }
        }
        Ok(out)
    }

    /// Calculate a constant, and before it those that it is calculated from: they can stand further down. `above` are those whose
    /// calculation asks for this one.
    fn define<'a>(
        &mut self,
        name: &'a str,
        definitions: &Definitions<'a>,
        above: &mut Vec<&'a str>,
    ) -> Result<()> {
        if self.values.contains_key(name) {
            return Ok(());
        }
        let equal = definitions.get(name).with_context(|| format!("no constant {name}"))?;
        ensure!(!above.contains(&name), "{name} is calculated from itself");
        above.push(name);
        let mut names = Vec::new();
        equal.iter().for_each(|term| in_term(term, &mut names));
        for name in names {
            self.define(name, definitions, above)?;
        }
        above.pop();
        let values = equal
            .iter()
            .map(|term| self.calculated(term))
            .collect::<Result<Vec<_>>>()
            .with_context(|| format!("the constant {name}"))?;
        let is = *values.first().with_context(|| format!("{name} has no value"))?;
        if let Some(other) = values.iter().find(|value| **value != is) {
            bail!("{name} is {other} by its definition");
        }
        self.values.insert(name.to_string(), is.term().with_context(|| format!("the constant {name}"))?);
        Ok(())
    }

    fn calculated(&self, term: &Term) -> Result<Value> {
        let too_large = "too large a constant";
        match term {
            Term::Node("math", parts) => Value::read(false, parts[0].text()),
            Term::Node("number", parts) => Value::read(true, parts[0].text()),
            Term::Node("constant", _) => self.calculated(self.value(term)?),
            Term::Node("prim", parts) => match (parts[0].text(), parts[1].parts()) {
                (name @ ("toNumber" | "toMath"), [of]) => {
                    Ok(Value { is_number: name == "toNumber", ..self.calculated(of)? })
                }
                ("neg", [of]) => {
                    let of = self.calculated(of)?;
                    Ok(Value { over: -of.over, ..of })
                }
                ("pow", [base, times]) => {
                    let (base, times) = (self.calculated(base)?, self.calculated(times)?);
                    ensure!(times.under == 1 && times.over >= 0, "a power of {times}");
                    let power = |x: i128| x.checked_pow(times.over.try_into().ok()?);
                    let (over, under) = power(base.over).zip(power(base.under)).context(too_large)?;
                    Ok(Value::new(base.is_number, over, under))
                }
                (name @ ("mul" | "add" | "sub"), [a, b]) => {
                    let (a, b) = (self.calculated(a)?, self.calculated(b)?);
                    ensure!(
                        a.is_number == b.is_number,
                        "a Number and a mathematical value in one calculation"
                    );
                    let over = match name {
                        "mul" => a.over.checked_mul(b.over),
                        _ => {
                            a.over.checked_mul(b.under).zip(b.over.checked_mul(a.under)).and_then(|(x, y)| {
                                if name == "add" { x.checked_add(y) } else { x.checked_sub(y) }
                            })
                        }
                    };
                    let (over, under) = over.zip(a.under.checked_mul(b.under)).context(too_large)?;
                    Ok(Value::new(a.is_number, over, under))
                }
                _ => bail!("not a value of a constant: {term:?}"),
            },
            _ => bail!("not a value of a constant: {term:?}"),
        }
    }

    /// Whether the text has this table.
    fn has_table(&self, table: &Term) -> bool {
        let table = named(table);
        self.headings.range((table.clone(), 0)..).next().is_some_and(|((of, _), _)| *of == table)
    }

    /// The value of the constant that `term` names.
    fn value(&self, term: &Term) -> Result<&Term> {
        let name = term.parts()[0].text();
        self.values.get(name).with_context(|| format!("no constant {name}"))
    }

    fn term(&self, term: &Term) -> Result<Term> {
        let all = |parts: &[Term]| parts.iter().map(|p| self.term(p)).collect::<Result<Vec<_>>>();
        Ok(match term {
            Term::Node("constant", _) => self.value(term)?.clone(),
            Term::Node("prim", parts) if parts[0].text() == "tableColumn" => {
                let [table, column] = parts[1].parts() else { bail!("not a column: {term:?}") };
                let column = self.heading(table, column)?;
                let cells = self.columns.get(&(named(table), named(&column)));
                Term::node(
                    "list",
                    vec![Term::List(cells.with_context(|| format!("no column {term:?}"))?.clone())],
                )
            }
            // “each row of” a table: a Record with a field for each column that is looked at.
            Term::Node("prim", parts) if parts[0].text() == "tableRows" => {
                let rows = self.rows(&parts[1].parts()[0])?;
                Term::node(
                    "list",
                    vec![Term::List(rows.into_iter().map(|row| record("Record", row)).collect())],
                )
            }
            // “a _r_ with the fields that _table_ calculates”: the names are in its first column.
            Term::Node("prim", parts) if parts[0].text() == "recordOfColumn" => {
                let [of, table, column] = parts[1].parts() else { bail!("not a Record: {term:?}") };
                let mut fields = Vec::new();
                for row in self.rows(table)? {
                    let Some((_, Term::Node("fieldname", name))) = row.first() else {
                        bail!("the first column of {} has no names of fields", named(table))
                    };
                    let cell = row.iter().find(|(heading, _)| *heading == named(column));
                    let (_, cell) =
                        cell.with_context(|| format!("no column {} to look up", named(column)))?;
                    fields.push((name[0].text().to_string(), self.term(cell)?));
                }
                record(&named(of), fields)
            }
            Term::Node("prim", parts) if parts[0].text() == "anonymousFunction" => {
                let clause = named(&parts[1].parts()[0]);
                let created = self.functions.get(&clause);
                created.with_context(|| format!("no function is defined in {clause}"))?.clone()
            }
            // “the _to_ in the row whose _from_ is _key_”. A table of another text is there when the program runs, and `calls` finds a name that
            // no text has.
            Term::Node(head @ ("prim" | "pred"), parts)
                if matches!(parts[0].text(), "tableValue" | "isInTable")
                    && parts[1].parts().len() > 2
                    && self.has_table(&parts[1].parts()[0]) =>
            {
                let [table, from, key, rest @ ..] = parts[1].parts() else {
                    unreachable!("they were counted")
                };
                let mut args = vec![table.clone(), self.heading(table, from)?, self.term(key)?];
                args.extend(rest.iter().map(|to| self.heading(table, to)).collect::<Result<Vec<_>>>()?);
                for column in [&args[1]].into_iter().chain(&args[3..]) {
                    let cells = self.columns.get(&(named(table), named(column)));
                    let cells =
                        cells.with_context(|| format!("no column {} in {}", named(column), named(table)))?;
                    let no_value = cells.iter().find(|cell| !matches!(literal(cell), Ok(Some(_))));
                    ensure!(
                        no_value.is_none(),
                        "{} in {} has no value: {no_value:?}",
                        named(column),
                        named(table)
                    );
                    let is_twice = cells.iter().enumerate().any(|(i, cell)| cells[..i].contains(cell));
                    ensure!(*column != args[1] || !is_twice, "{} has {} twice", named(table), named(column));
                }
                Term::Node(head, vec![parts[0].clone(), Term::List(args)])
            }
            Term::Node("prim", parts) if parts[0].text() == "recordOfAll" => {
                let [of, value] = parts[1].parts() else { bail!("not a Record: {term:?}") };
                let of = of.parts().first().context("a Record without a name")?;
                let fields = self
                    .fields
                    .get(of.text())
                    .with_context(|| format!("no table has the fields of {}", of.text()))?;
                let value = self.term(value)?;
                let field = |name: &Term| Term::node("init", vec![name.clone(), value.clone()]);
                Term::node("record", vec![of.clone(), Term::List(fields.iter().map(field).collect())])
            }
            Term::Node("tamong", parts) => {
                let mut types: Vec<Term> = Vec::new();
                for value in self.listed(&parts[0])? {
                    let kind = Term::node("tvalue", vec![value]);
                    if !types.contains(&kind) {
                        types.push(kind);
                    }
                }
                ensure!(!types.is_empty(), "a type without values: {term:?}");
                if types.len() == 1 {
                    types.remove(0)
                } else {
                    Term::node("teither", vec![Term::List(types)])
                }
            }
            Term::Node(head, parts) => Term::Node(head, all(parts)?),
            Term::List(parts) => Term::List(all(parts)?),
            Term::Word(_) | Term::Meta(_) => term.clone(),
        })
    }

    /// The values of a List that a table has: a column, the cell of one row, or all that the cells of a column list.
    fn listed(&self, term: &Term) -> Result<Vec<Term>> {
        let args = |parts: &[Term]| parts[1].parts().to_vec();
        match term {
            Term::Node("list", parts) => Ok(parts[0].parts().to_vec()),
            Term::Node("prim", parts) => match (parts[0].text(), args(parts).as_slice()) {
                ("tableColumn", _) => self.listed(&self.term(term)?),
                ("flattened", [lists]) => {
                    let lists = self.listed(lists)?;
                    Ok(lists.iter().map(|list| self.listed(list)).collect::<Result<Vec<_>>>()?.concat())
                }
                ("tableValue", [table, from, key, to]) => {
                    let column = |of: &Term| {
                        let of = self.heading(table, of)?;
                        let cells = self.columns.get(&(named(table), named(&of)));
                        cells.with_context(|| format!("no column {} in {}", named(&of), named(table)))
                    };
                    let row = column(from)?.iter().position(|cell| cell == key);
                    let row = row.with_context(|| format!("no row {key:?} in {}", named(table)))?;
                    self.listed(&column(to)?[row])
                }
                _ => bail!("not a List of a table: {term:?}"),
            },
            _ => bail!("not a List: {term:?}"),
        }
    }

    /// The rows of a table: the heading of each column that is looked at, with the cell.
    fn rows(&self, table: &Term) -> Result<Vec<Vec<(String, Term)>>> {
        let table = named(table);
        let headings: Vec<&String> = self
            .headings
            .range((table.clone(), 0)..)
            .take_while(|((of, _), _)| *of == table)
            .map(|(_, h)| h)
            .collect();
        let columns = headings.iter().map(|heading| &self.columns[&(table.clone(), heading.to_string())]);
        let columns: Vec<&Vec<Term>> = columns.collect();
        let height = columns.first().with_context(|| format!("no columns of {table} have a name"))?.len();
        let row = |i: usize| {
            let cells = headings.iter().zip(&columns);
            cells.map(|(heading, cells)| (heading.to_string(), cells[i].clone())).collect()
        };
        Ok((0..height).map(row).collect())
    }

    /// A column that steps name by its heading, or by the number that it has in the text.
    fn heading(&self, table: &Term, column: &Term) -> Result<Term> {
        if !column.is("math") {
            return Ok(column.clone());
        }
        let number = named(column).parse()?;
        let heading = self.headings.get(&(named(table), number));
        let heading =
            heading.with_context(|| format!("{} has no column {number} to look up", named(table)))?;
        Ok(Term::node("string", vec![Term::word(heading)]))
    }

    /// The value of a cell that a table calculates: `3.6 × 10<sup>12</sup>`. One that calculates with an alias of the steps is as it is.
    fn cell(&self, cell: &Term) -> Result<Term> {
        fn has_alias(term: &Term) -> bool {
            term.is("var") || term.parts().iter().any(has_alias)
        }
        match cell {
            Term::Node("prim" | "constant", _) if !has_alias(cell) => self.calculated(cell)?.term(),
            _ => Ok(cell.clone()),
        }
    }

    fn lines(&self, lines: &[Line]) -> Result<Vec<Line>> {
        let one = |line: &Line| {
            let (label, step) = (line.label.clone(), self.term(&line.step)?);
            Ok(Line { label, step, body: self.lines(&line.body)? })
        };
        lines.iter().map(one).collect()
    }

    /// Put the values in the place of the names, in steps and in the types of headers.
    pub fn put_in(&self, parts: &mut [Transcribed]) -> Result<()> {
        for item in parts.iter_mut().flat_map(|part| &mut part.clauses).flat_map(|clause| &mut clause.items) {
            match item {
                Item::Algorithm(header, steps) => {
                    let params = header.params.iter().map(|p| self.term(p)).collect::<Result<_>>()?;
                    let returns = header.returns.as_ref().map(|r| self.term(r)).transpose()?;
                    *header = Header { params, returns, ..header.clone() };
                    *steps = self.lines(steps)?;
                    // “When such a function _F_ is called”: _F_ is the function that runs. The first step says so with its own, so that the others keep
                    // their numbers.
                    if let (Some([function, ..]), Some(first)) = (header.fact("called"), steps.first_mut()) {
                        let active =
                            Term::node("prim", vec![Term::word("activeFunction"), Term::List(vec![])]);
                        let named = Line::of(Term::node("let", vec![function.parts()[0].clone(), active]));
                        *first = Line {
                            label: None,
                            step: Term::node(SEVERAL, vec![]),
                            body: vec![named, first.clone()],
                        };
                    }
                }
                Item::Rule(_, steps) | Item::Property(_, _, steps) => *steps = self.lines(steps)?,
                Item::Members(members) => {
                    members.all =
                        members.all.iter().map(|member| self.term(member)).collect::<Result<_>>()?;
                }
                _ => {}
            }
            let table = match item {
                Item::Table(table) | Item::Members(Members { table: Some(table), .. }) => table,
                _ => continue,
            };
            for row in &mut table.rows {
                let cells = row.parts().iter().map(|cell| self.cell(cell));
                *row = Term::node("row", cells.collect::<Result<Vec<_>>>()?);
            }
        }
        Ok(())
    }
}

/// The constants that a term names.
fn in_term<'a>(term: &'a Term, out: &mut Vec<&'a str>) {
    match term {
        Term::Node("constant", parts) => out.push(parts[0].text()),
        _ => term.parts().iter().for_each(|part| in_term(part, out)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parts(definition: &str) -> Vec<Transcribed> {
        let text = format!(
            "\
clause sec-a

  constants
    where constant(@secondsPerDay, 86400)
    where constant(@msPerDay, 86400000𝔽, {definition})

  operation Days(t: Number): Number
    return t / @msPerDay
"
        );
        vec![Transcribed {
            id: "sec-a".into(),
            top: "sec-a".into(),
            clauses: crate::file::parse(&text).expect("the notation reads"),
            layout: String::new(),
            words: crate::layout::Words::default(),
        }]
    }

    /// spec 010 FR1: a constant stands for its value.
    #[test]
    fn a_constant_is_its_value() {
        let mut parts = parts("1000𝔽 * #toNumber(@secondsPerDay)");
        let constants = Constants::of(&parts, &[]).expect("they are defined");
        constants.put_in(&mut parts).expect("they are known");
        assert!(crate::file::show(&parts[0].clauses).contains("return t / 86400000𝔽"));
    }

    /// spec 010 FR3: a definition that gives another number than the text says is refused.
    #[test]
    fn a_constant_with_two_values_is_refused() {
        let error =
            Constants::of(&parts("100𝔽 * #toNumber(@secondsPerDay)"), &[]).err().expect("the numbers differ");
        assert!(format!("{error:#}").contains("msPerDay is 8640000 by its definition"), "{error:#}");
        let error =
            Constants::of(&parts("1000 * #toNumber(@secondsPerDay)"), &[]).err().expect("the types differ");
        let expected = "a Number and a mathematical value in one calculation";
        assert!(format!("{error:#}").contains(expected), "{error:#}");
        let error = Constants::of(&parts("@msPerDay"), &[]).err().expect("it is no calculation");
        assert!(format!("{error:#}").contains("msPerDay is calculated from itself"), "{error:#}");
    }

    /// spec 010 FR1: a constant can be calculated from one that stands further down, with powers, differences and decimals, and its value
    /// can be the last.
    #[test]
    fn a_constant_is_calculated() {
        let text = "\
clause sec-a

  constants
    where constant(@most, 10 ^ 8 * @small, 8.64 * 10 ^ 21)
    where constant(@least, - @most, -8.64 * 10 ^ 21)
    where constant(@small, 10 ^ 6 * #toMath(@msPerDay), 8.64 * 10 ^ 13)
    where constant(@msPerDay, 86400000𝔽)
    where constant(@longest, 2 ^ 53 * 10 ^ 9 - 1, 9007199254740991999999999)
";
        let mut parts = parts("1𝔽");
        parts[0].clauses = crate::file::parse(text).expect("the notation reads");
        let constants = Constants::of(&parts, &[]).expect("they are defined");
        let value = |name: &str| constants.values[name].parts()[0].text().to_string();
        assert_eq!(value("most"), "8640000000000000000000");
        assert_eq!(value("least"), "-8640000000000000000000");
        assert_eq!(value("small"), "86400000000000");
        assert_eq!(value("longest"), "9007199254740991999999999");
    }
}
