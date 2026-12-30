//! The lines of an RFC without its pages, and its paragraphs.

use units::sentences::Form;

use crate::sections::numbered;

/// The lines of the text. Of the breaks between pages nothing is left: no footer, no header, and none of the empty lines
/// around them, so that a paragraph that goes over a break is one.
pub fn lines(text: &str) -> Vec<String> {
    // A break is a line of its own, also where the next page begins right behind it.
    let text = text.replace(['\r', '\u{feff}'], "").replace(BREAK, "\u{c}\n");
    let mut all: Vec<&str> = text.split('\n').collect();
    // Some old drafts have pages with a margin, which every line of theirs has. What a text means by its columns begins behind it.
    let has_pages = all.iter().any(|line| is_footer(line));
    let margin = all.iter().filter(|line| has_pages && !is_empty(line)).map(|line| indentation(line)).min();
    for line in all.iter_mut().filter(|line| !is_empty(line)) {
        *line = &line[margin.unwrap_or(0)..];
    }
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    while i < all.len() {
        if !is_footer(all[i]) && !all[i].ends_with(BREAK) {
            out.push(all[i].trim_end().to_string());
            i += 1;
            continue;
        }
        i += usize::from(is_footer(all[i]));
        while all.get(i).is_some_and(|line| is_empty(line)) {
            i += 1;
        }
        i += usize::from(all.get(i).is_some_and(|line| is_header(line)));
        while all.get(i).is_some_and(|line| is_empty(line)) {
            i += 1;
        }
        while out.last().is_some_and(String::is_empty) {
            out.pop();
        }
        // A heading stands alone.
        let is_alone = all.get(i + 1).is_none_or(|line| is_empty(line));
        let is_heading = |line: &str| is_alone && numbered(line).is_some();
        let goes_on =
            out.last().zip(all.get(i)).is_some_and(|(last, next)| goes_on(last, next) && !is_heading(next));
        if !goes_on {
            out.push(String::new());
        }
    }
    out
}

const BREAK: char = '\u{c}';

/// Whether nothing is in a line; Rust counts the break as a space.
fn is_empty(line: &str) -> bool {
    line.trim().is_empty()
}

/// `Josefsson & Liusvaara         Informational                     [Page 12]`, and in an old draft `Kaukonen,Thayer             Page [4]`.
fn is_footer(line: &str) -> bool {
    let line = line.trim_end();
    line.strip_suffix(']')
        .and_then(|line| line.rsplit_once("[Page ").or(line.rsplit_once("  Page [")))
        .is_some_and(|(_, number)| {
            let number = number.trim();
            !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit() || b"ivxl".contains(&b))
        })
}

/// `RFC 8032                 EdDSA: Ed25519 and Ed448            January 2017`, and in a draft
/// `Internet-Draft                 hybrid-kems                     July 2026`, or `Internet Draft`.
fn is_header(line: &str) -> bool {
    let line = line.trim_end();
    let of_rfc = line.strip_prefix("RFC ").map(|rest| rest.trim_start_matches(|c: char| c.is_ascii_digit()));
    let of_draft = line.strip_prefix("Internet").and_then(|line| line.strip_prefix(['-', ' ']));
    let after = of_rfc.or(of_draft.and_then(|line| line.strip_prefix("Draft")));
    let year = line.rsplit(' ').next().unwrap_or_default();
    after.is_some_and(|after| after.starts_with("  "))
        && year.len() == 4
        && year.bytes().all(|b| b.is_ascii_digit())
}

/// A line that only says where code begins or ends: `<CODE BEGINS>`, `---- End code block ----`. It is between paragraphs.
fn is_mark_of_code(line: &str) -> bool {
    let line = line.trim();
    let is_block = matches!(line.trim_matches('-').trim(), "Begin code block" | "End code block");
    is_block || line.starts_with("<CODE BEGINS>") || line.starts_with("<CODE ENDS>")
}

pub fn indentation(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// Whether the paragraph that ends a page with `last` goes on with `next`.
fn goes_on(last: &str, next: &str) -> bool {
    let end = last.trim_end_matches(['"', '\'', ')', ']', '*', '_']);
    let is_open = !end.ends_with(['.', ':', '!', '?', ';']) && !last.is_empty();
    let is_below =
        indentation(next) == indentation(last) || mark(last).is_some_and(|text| text == indentation(next));
    is_open && is_below && mark(next).is_none()
}

/// Where the text of an item starts that begins with a mark: `o  …`, `*  …`, `1.  …`, `(a) …`.
pub fn mark(line: &str) -> Option<usize> {
    let start = indentation(line);
    let (word, rest) = line[start..].split_once(' ')?;
    let is_numbered = |inside: &str| {
        let is_letter = inside.len() == 1 && inside.bytes().all(|b| b.is_ascii_alphabetic());
        is_letter
            || !inside.is_empty()
                && inside.len() < 4
                && inside.bytes().all(|b| b.is_ascii_digit() || b"ivx".contains(&b))
    };
    let is_mark = matches!(word, "o" | "*" | "-" | "+" | "•" | "–" | "—" | "--")
        || word.strip_suffix(['.', ')']).is_some_and(|inside| is_numbered(inside.trim_start_matches('(')));
    (is_mark && !rest.trim().is_empty()).then(|| line.len() - rest.trim_start().len())
}

/// A paragraph: lines with none that is empty between them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Paragraph {
    pub lines: Vec<String>,
    /// What it is made of, where the text says so itself, as a page in HTML does with its elements. That of an RFC is told by how its lines
    /// look (`crate::notation::form`).
    pub form: Option<Form>,
}

impl Paragraph {
    pub fn of(lines: Vec<String>) -> Paragraph {
        Paragraph { lines, form: None }
    }

    pub fn text(&self) -> String {
        self.lines.join("\n")
    }

    /// Whether it is made of sentences, and not of code, a table or a figure.
    pub fn is_prose(&self) -> bool {
        if let Some(form) = self.form {
            return form == Form::Prose;
        }
        const SIGNS: [&str; 15] = [
            "::=", "+-", "-+", "+=", "/*", "*/", "==>", "-->", "<--", "->  ", "<-  ", "();", "enum {",
            "enum{", "struct {",
        ];
        let text = self.text();
        let lines: Vec<&str> = self.lines.iter().map(|line| line.trim()).collect();
        // A line between two bars, or with a bar between two spaces, and not the name of a header: `|Upgrade|`.
        let is_cell = |line: &&str| {
            let is_between = line.starts_with('|') && line.ends_with('|') && line.contains(' ');
            is_between || line.contains(" | ") && !is_of_a_sentence(line)
        };
        // A call in C, and not the end of an item: `b) this key shall be a green one (with three locks);`. What is called stands before its
        // parenthesis, and in words there is a space: `is related to the formats of LZ77 (see reference [2]);`.
        let whole = text.split_whitespace().collect::<Vec<_>>().join(" ");
        let is_of_words = |line: &str| {
            let mut opens = line.match_indices('(').peekable();
            opens.peek().is_some() && opens.all(|(at, _)| line[..at].ends_with(' ')) && is_of_a_sentence(line)
        };
        let is_call = |line: &&str| line.ends_with(");") && !line.contains(". ") && !is_of_words(line);
        let is_apart = |(at, _): (usize, &str)| whole[..at].ends_with(' ');
        let is_item_of_words = is_of_a_sentence(&whole)
            && mark(&whole).is_some()
            && !whole.contains(['*', '=', '['])
            && whole.match_indices('(').all(is_apart);
        let has_calls = lines.iter().any(is_call) && !is_item_of_words;
        if SIGNS.iter().any(|sign| text.contains(sign))
            || has_calls
            || lines.iter().any(|line| is_cell(line) || is_code(line))
        {
            return false;
        }
        // `name = what it is`, which can go on in the lines below it.
        let is_equation = lines[0].split_once(" =").is_some_and(|(name, value)| {
            let is_name = !name.trim().contains(' ') || name.ends_with(')') && !name.contains(". ");
            is_name && (value.is_empty() || value.starts_with([' ', '/']))
        });
        if is_equation {
            return false;
        }
        // In a sentence most of what is there are letters, and there are more words than wide gaps.
        let visible = text.chars().filter(|c| !c.is_whitespace()).count();
        let letters = text.chars().filter(|c| c.is_alphabetic()).count();
        let words = text.split_whitespace().filter(|word| word.chars().any(char::is_alphabetic)).count();
        let gaps: usize = self.lines.iter().map(|line| gaps(line)).sum();
        let is_whole = words >= 3 && lines.last().is_some_and(|line| line.ends_with(['.', ':', ';', ',']));
        let is_of_words = (words >= 4 || is_whole) && letters * 10 >= visible * 7;
        is_of_words && gaps * 4 <= words && gaps < lines.len().max(2) || is_a_sentence_with_formulas(&text)
    }
}

/// Whether a text is a sentence with formulas in it, which have more signs than letters: "If Z is an integer, 0 ≤ Z < 2^{128}, then
/// Z=2^{64}X + Y, where 0 ≤ X < 2^{64} and 0 ≤ Y < 2^{64}." (FIPS 180-4, 3.1).
fn is_a_sentence_with_formulas(text: &str) -> bool {
    let is_plain = |word: &&str| {
        let word =
            word.trim_matches(|c: char| matches!(c, '.' | ',' | ';' | ':' | '(' | ')' | '"' | '“' | '”'));
        word.len() > 1 && word.bytes().all(|b| b.is_ascii_lowercase())
    };
    let first = &text[mark(text).unwrap_or(indentation(text))..];
    let words = first.split_whitespace().filter(|word| word.contains(char::is_alphabetic)).count();
    let plain = first.split_whitespace().filter(is_plain).count();
    let ends = first.trim_end().ends_with(['.', ':', ';', ',']);
    // A line of nothing but digits is data, whatever stands around it.
    let is_of_digits =
        |line: &str| line.trim().len() > 30 && line.trim().bytes().all(|b| b.is_ascii_hexdigit());
    ends && plain >= 4
        && plain * 3 >= words
        && first.lines().all(|line| gaps(line) == 0 && !is_of_digits(line))
}

/// Whether a line is a comment of ASN.1.
fn is_comment(line: &str) -> bool {
    line.trim_start().starts_with("-- ")
}

/// Whether a line is one of code: in C, in Python, or a comment of ASN.1.
fn is_code(line: &str) -> bool {
    let is_python =
        line.starts_with("def ") && line.ends_with(':') || line.starts_with("return ") && line.ends_with(')');
    // What is all in braces is no sentence, whatever its strings say: JSON.
    let is_c = line.ends_with(['{', '}']) && (line.starts_with('{') || !is_of_a_sentence(line))
        || line.ends_with("};");
    is_python
        || is_c
        || line.starts_with("--")
        || line.starts_with("//")
        || line.starts_with('#') && !line.contains(' ')
}

/// Whether most of a line are words, though it has a sign of code or of a table: `use HMAC-SHA1(key, "salt" | user_name) to
/// generate the salts`.
fn is_of_a_sentence(line: &str) -> bool {
    let is_plain = |word: &&str| {
        let word = word.trim_end_matches(['.', ',', ';', ':']);
        word.len() > 1 && word.bytes().all(|b| b.is_ascii_lowercase())
    };
    let plain = line.split_whitespace().filter(is_plain).count();
    plain > 3 && plain * 5 >= line.split_whitespace().count() * 2 && gaps(line) == 0
}

/// The places inside of a line where three spaces and more follow each other, as between the columns of a table.
pub fn gaps(line: &str) -> usize {
    let start = mark(line).unwrap_or(indentation(line));
    line[start..].split("   ").filter(|part| !part.trim().is_empty()).count().saturating_sub(1)
}

/// The paragraphs of some lines. Each item of a list is one, also where nothing is between them.
pub fn paragraphs(lines: &[String]) -> Vec<Paragraph> {
    let mut found: Vec<Paragraph> = Vec::new();
    let mut open: Vec<String> = Vec::new();
    for line in lines {
        let is_new_item = open.last().is_some_and(|last| {
            // A line of prose can begin with what looks like a mark: `in section\n3. The key …`.
            let is_after = last.ends_with(['.', ':', ';', ',', '!', '?', ')', '"'])
                || last.ends_with(" and")
                || last.ends_with(" or");
            // A comment of ASN.1 goes on in the next line with its sign, `--`.
            let goes_on = is_comment(line) && is_comment(last);
            mark(line).is_some() && (is_after || mark(&open[0]).is_some()) && !goes_on
        });
        let is_between = line.is_empty() || is_mark_of_code(line);
        if (is_between || is_new_item) && !open.is_empty() {
            found.push(Paragraph::of(std::mem::take(&mut open)));
        }
        if !is_between {
            open.push(line.clone());
        }
    }
    if !open.is_empty() {
        found.push(Paragraph::of(open));
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(text: &str) -> Vec<Paragraph> {
        paragraphs(&lines(text))
    }

    /// spec 004 FR25: nothing of a break between pages is left, and what it cuts in two is whole again.
    #[test]
    fn pages_are_joined() {
        let page = |before: &str, after: &str| {
            format!(
                "{before}\n\n\n\nA. Author & Other          Standards Track                    [Page 12]\n\u{c}\n\
                 RFC 8032            EdDSA: Ed25519 and Ed448            January 2017\n\n\n{after}\n"
            )
        };
        let texts = |before: &str, after: &str| {
            read(&page(before, after)).iter().map(Paragraph::text).collect::<Vec<_>>()
        };
        assert_eq!(texts("   The key MUST", "   be secret."), ["   The key MUST\n   be secret."]);
        assert_eq!(
            texts("   The key is secret.", "   The nonce is not."),
            ["   The key is secret.", "   The nonce is not."]
        );
        assert_eq!(texts("   o  one MUST", "      be first"), ["   o  one MUST\n      be first"]);
        assert_eq!(texts("   o  one", "   o  two"), ["   o  one", "   o  two"]);
        assert_eq!(texts("3.  Keys", "   A key is"), ["3.  Keys", "   A key is"]);
        assert_eq!(
            texts("3. Keys", "3.1. Their size\n\nA key is"),
            ["3. Keys", "3.1. Their size", "A key is"]
        );
        // A break that has its header in the line of the form feed.
        let text =
            "   one\n\nX             [Page 1]\n\u{c}RFC 1035        Domain        November 1987\n\n   two.\n";
        assert_eq!(read(text)[0].text(), "   one\n   two.");
        assert!(!is_footer("see [Page X]") && !is_header("RFC 8032 is about curves"));
        // The header of a draft.
        let text = "   one\n\nX         [Page 1]\n\u{c}\nInternet-Draft      hybrid-kems      July 2026\n\n   two.\n";
        assert_eq!(read(text)[0].text(), "   one\n   two.");
        // An old draft, all of it behind a margin.
        let text = "     one\n\n  X       Page [1]\n\u{c}\n\n  Internet Draft      ARCFOUR      July, 1999\n\n     two.\n\n  1. Three\n";
        let own: Vec<String> = read(text).iter().map(Paragraph::text).collect();
        assert_eq!(own, ["   one\n   two.", "1. Three"]);
        // One without a header: what comes after it is text.
        assert_eq!(read("   one\n\nX             [Page 1]\n\u{c}\n   two.\n")[0].text(), "   one\n   two.");
        assert_eq!(read("   one\n\u{c}   two.\n")[0].text(), "   one\n   two.");
    }

    /// spec 004 FR25: items of a list are paragraphs of their own, and a number that a line begins with is none.
    #[test]
    fn items_are_paragraphs() {
        let count = |text: &str| read(text).len();
        assert_eq!(count("   o  one\n   o  two\n      more\n   o  three"), 3);
        assert_eq!(count("   Do this:\n   1.  one\n   2.  two"), 3);
        assert_eq!(count("   as it is in section\n   3. The key is"), 1);
        assert_eq!(count("  -- 2 are used, the version must be v2, else it\n  -- should be v1"), 1);
        // The marks around code are no part of what is before or after them.
        let text = "   one\n   ---- Begin code block ----------\n   int a;\n   ---- End code block ----\n   These must be one.";
        assert_eq!((count(text), read(text)[2].is_prose()), (3, true));
    }

    /// spec 004 FR25: sentences are told from tables, figures and code.
    #[test]
    fn prose_is_told_apart() {
        let is_prose = |text: &str| read(text)[0].is_prose();
        assert!(is_prose(
            "   The inputs to the verification procedure are the public key A, a 32-octet\n   string."
        ));
        assert!(is_prose("   o  When the value is absent, the server MUST send \"illegal_parameter\"."));
        assert!(is_prose("   1.   First, hash the octet string of the message with SHA-512."));
        assert!(is_prose(
            "    5.   The request MUST contain an |Upgrade| header field whose value\n        MUST include it."
        ));
        assert!(is_prose(
            "      |  NOTE: The seed-only format is RECOMMENDED as it is the most\n      |  compact one."
        ));
        assert!(is_prose("       version must be 3."));
        assert!(is_prose(
            "   \"seed key\" and then use HMAC-SHA1(seed_key, \"salt\" | user_name) to\n   generate the salts [HMAC]."
        ));
        assert!(is_prose("   describes TLS Version 1.2, which uses the version { 3, 3 }\n   as its number."));
        assert!(is_prose(
            "   o  MOST (the longest text that it takes) is 274,877,906,880 bytes, or\n      almost 256 GB."
        ));
        // An item that ends as a call in C does.
        assert!(is_prose(
            "   a) whoever opens the box shall leave the blue key where it is and take the\n      green one (if there is any at all);"
        ));
        assert!(is_prose("   – this key shall be a green one for a box of oak (with three locks);"));
        assert!(is_prose(
            // RFC 1951, 4.
            "   compression algorithm, the format is related to the compressed\n   formats produced by LZ77 (Lempel-Ziv 1977, see reference [2] below);\n   since many variations of LZ77 are patented, it is strongly"
        ));
        assert!(is_prose(
            // FIPS 180-4, 3.1.
            "If Z is an integer, 0 ≤ Z < 2^{128}, then Z=2^{64}X + Y, where 0 ≤ X < 2^{64} and 0 ≤ Y < 2^{64}."
        ));
        for text in [
            "   Certificate  ::=  SEQUENCE  {\n        tbsCertificate       TBSCertificate }",
            "   | Parameter | Value                 |\n   | p         | p of edwards25519 |",
            "   +-+-+-+-+\n   | type  |\n   +-+-+-+-+",
            "   struct {\n       opaque random[32];\n   } Random;",
            "   Name            Length    Notes\n   ALG_ID          2         a number\n   KEY             32        a key",
            "   d75a980182b10ab7d54bfed3c964073a\n   0ee172f3daa62325af021a68f707511a",
            "   T(i) = HMAC(K, T(i-1) | i)",
            "   a) then call the function of the state that is there, final(ctx, out);",
            "   0128a1f7837e53b21ee37f0b4d08c76180305d5d854a1bcf3885471610646795\n   7d\n   What comes out of it is a text without a byte.",
            "   {\"busy\": true, \"message\": \"Your call is very important to us\"}",
            "       application_traffic_secret_N+1 =\n           HKDF-Expand-Label(application_traffic_secret_N, the traffic)",
            "   text =                byte-string\n        ;default is to interpret this as UTF8 text.",
            "   def verify(public, message, signature):\n       return curve.verify(public, message, signature)",
            "   int hkdf(SHAversion whichSha, const unsigned char *salt, int salt_len,\n       const unsigned char *ikm, int ikm_len);",
        ] {
            assert!(!is_prose(text), "{text}");
        }
    }
}
