//! Citations of specs in text: `spec 002 FR7`, `spec 002 FR7, FR10`, `spec 003 FR1–FR5`,
//! `specs 002, 003`, `spec 001 DEC-6` (specs/README.md).

/// What a citation names inside a spec.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Item {
    Requirement(u16),
    Decision(u16),
    Question(u16),
}

impl std::fmt::Display for Item {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Item::Requirement(n) => write!(f, "FR{n}"),
            Item::Decision(n) => write!(f, "DEC-{n}"),
            Item::Question(n) => write!(f, "OQ{n}"),
        }
    }
}

/// One spec, or one item of a spec, named at a line of a text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Citation {
    pub spec: u16,
    pub item: Option<Item>,
    /// 1-based.
    pub line: usize,
}

/// Every citation in `text`, in order.
pub fn citations(text: &str) -> Vec<Citation> {
    let mut found = Vec::new();
    for (i, line) in text.lines().enumerate() {
        for (at, _) in line.match_indices("pec") {
            let head = &line[..at];
            let Some(before) = head.strip_suffix(['s', 'S']) else { continue };
            if before.ends_with(char::is_alphanumeric) {
                continue;
            }
            let after = &line[at + "pec".len()..];
            let mut cursor = Cursor(after.strip_prefix('s').unwrap_or(after));
            if cursor.spaces() > 0 {
                found.extend(cursor.specs().into_iter().map(|(spec, item)| Citation {
                    spec,
                    item,
                    line: i + 1,
                }));
            }
        }
    }
    found
}

/// The specs a "Builds on" field names: `spec 001, spec 002`, `spec 001–005`.
pub fn spec_numbers(field: &str) -> Vec<u16> {
    citations(field).iter().map(|c| c.spec).collect()
}

/// A position in one line of text.
#[derive(Clone, Copy)]
struct Cursor<'a>(&'a str);

impl<'a> Cursor<'a> {
    fn eat(&mut self, prefix: &str) -> bool {
        match self.0.strip_prefix(prefix) {
            Some(rest) => {
                self.0 = rest;
                true
            }
            None => false,
        }
    }

    fn spaces(&mut self) -> usize {
        let trimmed = self.0.trim_start_matches(' ');
        let n = self.0.len() - trimmed.len();
        self.0 = trimmed;
        n
    }

    /// Digits not followed by a letter or a digit.
    fn number(&mut self) -> Option<(u16, usize)> {
        let len = self.0.bytes().take_while(u8::is_ascii_digit).count();
        let rest = &self.0[len..];
        if len == 0 || rest.starts_with(|c: char| c.is_alphanumeric()) {
            return None;
        }
        let n = self.0[..len].parse().ok()?;
        self.0 = rest;
        Some((n, len))
    }

    fn spec_number(&mut self) -> Option<u16> {
        let saved = *self;
        match self.number() {
            Some((n, 3)) => Some(n),
            _ => {
                *self = saved;
                None
            }
        }
    }

    fn item(&mut self) -> Option<Item> {
        let saved = *self;
        for (prefix, make) in
            [("FR", Item::Requirement as fn(u16) -> Item), ("DEC-", Item::Decision), ("OQ", Item::Question)]
        {
            if self.eat(prefix)
                && let Some((n, _)) = self.number()
            {
                return Some(make(n));
            }
            *self = saved;
        }
        None
    }

    /// The numbers from `first` to the end of the range, when a dash and `read` follow.
    fn range(&mut self, first: u16, read: impl Fn(&mut Self) -> Option<u16>) -> Vec<u16> {
        let saved = *self;
        if self.eat("–") || self.eat("-") {
            if let Some(last) = read(self)
                && last > first
            {
                return (first..=last).collect();
            }
            *self = saved;
        }
        vec![first]
    }

    /// `, `, ` and ` or `, and ` when `next` follows it.
    fn separated<T>(&mut self, next: impl Fn(&mut Self) -> Option<T>) -> Option<T> {
        let saved = *self;
        for separator in [", and ", ", ", " and "] {
            if self.eat(separator) {
                if let Some(found) = next(self) {
                    return Some(found);
                }
                *self = saved;
            }
        }
        None
    }

    fn items(&mut self, first: Item) -> Vec<Item> {
        let mut all = Vec::new();
        let mut next = Some(first);
        while let Some(item) = next {
            all.extend(match item {
                Item::Requirement(n) => self
                    .range(n, |c| match c.item() {
                        Some(Item::Requirement(m)) => Some(m),
                        _ => None,
                    })
                    .into_iter()
                    .map(Item::Requirement)
                    .collect(),
                other => vec![other],
            });
            next = self.separated(Cursor::item);
        }
        all
    }

    /// After `spec `: spec numbers, each with the items named after it.
    fn specs(&mut self) -> Vec<(u16, Option<Item>)> {
        let mut found = Vec::new();
        let mut next = self.spec_number();
        while let Some(first) = next {
            let numbers = self.range(first, Cursor::spec_number);
            let last = *numbers.last().expect("a range is never empty");
            found.extend(numbers.iter().filter(|n| **n != last).map(|n| (*n, None)));
            let saved = *self;
            self.spaces();
            match self.item() {
                Some(item) => found.extend(self.items(item).into_iter().map(|item| (last, Some(item)))),
                None => {
                    *self = saved;
                    found.push((last, None));
                }
            }
            next = self.separated(Cursor::spec_number);
        }
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What `text` cites, printed, with `N` in place of `spec` so this file cites nothing itself.
    fn cited(text: &str) -> String {
        let shown: Vec<String> = citations(&text.replace('§', "spec"))
            .iter()
            .map(|c| match c.item {
                Some(item) => format!("{:03} {item}", c.spec),
                None => format!("{:03}", c.spec),
            })
            .collect();
        shown.join("; ")
    }

    /// spec 003 FR6: `spec-check` finds the citation forms the repository uses.
    #[test]
    fn citation_forms_are_read() {
        for (text, expected) in [
            ("(§ 902 FR7)", "902 FR7"),
            ("§ 902 FR7, FR10 and FR15, § 904 FR10", "902 FR7; 902 FR10; 902 FR15; 904 FR10"),
            ("§ 910 FR1–FR3 say", "910 FR1; 910 FR2; 910 FR3"),
            ("§s 910, 911 and 915.", "910; 911; 915"),
            ("§ 901–903", "901; 902; 903"),
            ("§ 901 DEC-6", "901 DEC-6"),
            ("/-- § 912 FR4: rounding -/", "912 FR4"),
            ("§ 920, 921 FR3", "920; 921 FR3"),
            ("§ 912 FR8 fixes", "912 FR8"),
        ] {
            assert_eq!(cited(text), expected, "in `{text}`");
        }
    }

    /// spec 003 FR6: words that only look like citations are not.
    #[test]
    fn other_text_is_not_a_citation() {
        for text in ["in§ 902", "§ 90", "§ 9021", "§902", "a special 902", "§ 902a"] {
            assert_eq!(cited(text), "", "in `{text}`");
        }
    }

    /// spec 003 FR6: a citation is reported at its line.
    #[test]
    fn citations_have_lines() {
        let found = citations(&"a\n§ 902 FR7\n".replace('§', "spec"));
        assert_eq!(found[0].line, 2);
    }
}
