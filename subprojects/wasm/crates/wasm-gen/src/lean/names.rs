//! What the source's names are in Lean.

use spectec::il::{Atom, Id, Mix, Mixop};

/// The parts of the names of types, which the source writes together; each gets a capital. The longest that fits
/// is taken.
const PARTS: &[&str] = &[
    "abs", "addr", "arg", "array", "arrow", "bin", "binop", "block", "call", "cast", "catch", "code", "comp",
    "config", "const", "context", "ctxt", "data", "decl", "def", "dim", "elem", "exn", "export", "expr",
    "extern", "ext", "field", "final", "frame", "free", "func", "funcs", "global", "half", "heap", "host",
    "id", "idx", "import", "init", "inst", "instr", "label", "lane", "limits", "load", "local", "max", "mem",
    "min", "mode", "module", "mut", "name", "nat", "non", "null", "num", "ok", "op", "opt", "pack", "rec",
    "ref", "relaxed2", "relaxed4", "result", "shape", "sort", "start", "state", "storage", "store", "struct",
    "sub", "table", "tag", "test", "text", "type", "use", "val", "var", "vec",
];

/// Names that the parts do not give, or that would hide one of Lean's.
const TYPES: &[(&str, &str)] = &[
    ("type", "TypeDef"),
    ("zero", "ZeroOp"),
    ("half", "HalfOp"),
    ("num_", "Num_"),
    ("vec_", "Vec_"),
    ("lane_", "Lane_"),
    ("lit_", "Lit_"),
    ("pack_", "Pack_"),
    ("fNmag", "FNMag"),
    ("sx", "Sx"),
    ("sz", "Sz"),
    ("unop_", "UnOp"),
    ("binop_", "BinOp"),
    ("testop_", "TestOp"),
    ("relop_", "RelOp"),
    ("cvtop__", "CvtOp"),
    ("ishape", "IShape"),
    ("bshape", "BShape"),
    ("vvunop", "VVUnOp"),
    ("vvbinop", "VVBinOp"),
    ("vvternop", "VVTernOp"),
    ("vvtestop", "VVTestOp"),
    ("vunop_", "VUnOp"),
    ("vbinop_", "VBinOp"),
    ("vternop_", "VTernOp"),
    ("vtestop_", "VTestOp"),
    ("vrelop_", "VRelOp"),
    ("vshiftop_", "VShiftOp"),
    ("vswizzlop_", "VSwizzleOp"),
    ("vextunop__", "VExtUnOp"),
    ("vextbinop__", "VExtBinOp"),
    ("vextternop__", "VExtTernOp"),
    ("vcvtop__", "VCvtOp"),
    ("loadop_", "LoadOp"),
    ("storeop_", "StoreOp"),
    ("vloadop_", "VLoadOp"),
];

/// The name of a type.
pub fn typ(x: &str) -> String {
    if let Some((_, y)) = TYPES.iter().find(|(name, _)| *name == x) {
        return y.to_string();
    }
    // `uN`, `fN`, `iN`, `u32`, `f64`: the notation of the document.
    let mut cs = x.chars();
    if x.len() > 1 && cs.next().is_some_and(char::is_lowercase) && cs.next() == Some('N') {
        return x.to_string();
    }
    let mut rest = x;
    let mut out = String::new();
    while !rest.is_empty() {
        let part = PARTS.iter().filter(|p| rest.starts_with(**p)).max_by_key(|p| p.len());
        let n = part.map_or(rest.len(), |p| p.len());
        out += &capital(&rest[..n]);
        rest = &rest[n..];
    }
    out
}

fn capital(s: &str) -> String {
    s[..1].to_uppercase() + &s[1..]
}

const KEYWORDS: &[&str] = &[
    "Prop",
    "Sort",
    "Type",
    "abbrev",
    "at",
    "axiom",
    "break",
    "by",
    "calc",
    "catch",
    "class",
    "continue",
    "def",
    "deriving",
    "do",
    "elab",
    "else",
    "end",
    "example",
    "export",
    "extends",
    "false",
    "final",
    "finally",
    "for",
    "from",
    "fun",
    "global",
    "have",
    "if",
    "import",
    "in",
    "include",
    "inductive",
    "infix",
    "initialize",
    "instance",
    "let",
    "local",
    "macro",
    "match",
    "meta",
    "module",
    "mut",
    "mutual",
    "namespace",
    "nomatch",
    "notation",
    "of",
    "omit",
    "open",
    "partial",
    "postfix",
    "prefix",
    "private",
    "protected",
    "public",
    "return",
    "section",
    "set_option",
    "show",
    "structure",
    "syntax",
    "then",
    "theorem",
    "this",
    "true",
    "try",
    "universe",
    "unless",
    "unsafe",
    "variable",
    "where",
    "while",
    "with",
];

/// `x` as an identifier of Lean: a keyword gets a `_`.
pub fn ident(x: &str) -> String {
    let start = |c: char| c.is_ascii_alphabetic() || c == '_';
    let plain = x.starts_with(start)
        && x.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '\'' | '?' | '!'));
    assert!(plain, "the name {x}");
    if KEYWORDS.contains(&x) { format!("{x}_") } else { x.to_string() }
}

/// Types whose variables have their name, and what these are called: `Inn_1` is `inn_1`.
const TYPE_VARS: &[(&str, &str)] = &[
    ("Inn", "inn"),
    ("Fnn", "fnn"),
    ("Vnn", "vnn"),
    ("Cnn", "cnn"),
    ("Pnn", "pnn"),
    ("Jnn", "jnn"),
    ("Lnn", "lnn"),
    ("uN", "u"),
    ("sN", "s"),
    ("iN", "i"),
    ("fN", "f"),
    ("vN", "v"),
];

/// The name of a variable: `t_1*` is `t_1s`, `t_1**` is `t_1ss`, `t?` stays.
pub fn var(x: &str) -> String {
    // What the official tool calls the value of a production without a result.
    if x.starts_with("<implicit-prod-result>") {
        return "v".into();
    }
    // The reader puts a number behind `#` where it needs another name.
    let x = match x.split_once('#') {
        Some((name, rest)) => format!("{name}{}", rest.trim_start_matches(|c: char| c.is_ascii_digit())),
        None => x.to_string(),
    };
    let base = x.trim_end_matches(['*', '?', '+']);
    let mut out = base.to_string();
    for (t, name) in TYPE_VARS {
        if let Some(rest) = out.strip_prefix(t)
            && (rest.is_empty() || rest.starts_with(['_', '\'']))
        {
            out = format!("{name}{rest}");
            break;
        }
    }
    for c in x[base.len()..].chars() {
        out.push(if c == '?' { '?' } else { 's' });
    }
    ident(&out)
}

/// The name of a function, a relation or a grammar.
pub fn def(x: &str) -> String {
    ident(&x.replace('.', "_"))
}

/// The name of a rule.
pub fn rule(x: &str) -> String {
    let x = x.replace(['.', '-', '/'], "_");
    // Lean has names of its own under those of a type.
    if matches!(&*x, "rec" | "recOn" | "casesOn" | "below" | "brecOn") { x + "_" } else { ident(&x) }
}

/// What an atom is called: `REF.NULL` is `REF_NULL`, `_IDX` is `IDX`.
pub fn atom(a: &Atom) -> String {
    a.it.text().replace('.', "_").trim_matches('_').to_string()
}

/// The name of a case: its atoms that are words, or `mk`.
pub fn case(op: &Mixop) -> String {
    fn words<A>(m: &Mix<A>, out: &mut Vec<String>) {
        let word = |a: &Atom, out: &mut Vec<String>| {
            let s = atom(a);
            if s.starts_with(|c: char| c.is_ascii_alphabetic()) {
                out.push(s);
            }
        };
        match m {
            Mix::Arg(_) => {}
            Mix::Atom(a) => word(a, out),
            Mix::Brack(_, m, _) => words(m, out),
            Mix::Infix(m1, a, m2) => {
                words(m1, out);
                word(a, out);
                words(m2, out);
            }
            Mix::Seq(ms) => ms.iter().for_each(|m| words(m, out)),
        }
    }
    let mut out = Vec::new();
    words(op, &mut out);
    if out.is_empty() { "mk".to_string() } else { out.join("_") }
}

/// The name of a field, unless its case gives it none.
pub fn field(x: &Id) -> Option<String> {
    (&*x.it != "_").then(|| var(&x.it))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR1: names keep to the source's, in Lean's casing, and none is a keyword.
    #[test]
    fn names_are_leans() {
        let types =
            ["moduleinst", "absheaptype", "externidx", "Inn", "valtype", "hostfunc", "nonfuncs", "oktypeidx"];
        let expected =
            ["ModuleInst", "AbsHeapType", "ExternIdx", "Inn", "ValType", "HostFunc", "NonFuncs", "OkTypeIdx"];
        assert_eq!(types.map(typ), expected);
        assert_eq!(["fN", "u32", "s33", "vN"].map(typ), ["fN", "U32", "S33", "vN"]);
        assert_eq!(
            ["t_1*", "x**", "at", "val'*", "null?"].map(var),
            ["t_1s", "xss", "at_", "val's", "null?"]
        );
        assert_eq!(["Inn", "Inn_1", "M_1"].map(var), ["inn", "inn_1", "M_1"]);
        assert_eq!(["ref.test-true", "rec"].map(rule), ["ref_test_true", "rec_"]);
    }
}
