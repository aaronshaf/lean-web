//! Whether a pinned text is all of it (spec 003 FR7). A text can be many files: chapters that are pages of their own, a source that
//! includes others, data that an algorithm reads. What is here verifies whatever is not, so the text itself is asked what belongs to
//! it: what its sources include, and what its pages link beside them. Pictures, examples, styles and programs are left aside.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Component, Path, PathBuf};

use anyhow::{Context as _, Result};
use versions::{Input, Version};

/// The pages of a text, whose links lead to other parts of it.
const PAGES: [&str; 3] = ["html", "htm", "xhtml"];

/// The sources that a page is built from. A link in one is of the page that will be; what it includes is in the text.
const SOURCES: [&str; 5] = ["bs", "emu", "md", "adoc", "rst"];

/// What a link can lead to that is part of a text: pages, data, and schemas and grammars.
const PARTS: [&str; 16] = [
    "html", "htm", "xhtml", "md", "txt", "json", "xml", "csv", "idl", "webidl", "yaml", "yml", "rng", "dtd",
    "xsd", "abnf",
];

/// Directories of what only shows something, also where that is a page: `examples/rtl-grid-axis.html`, and `images/longdesc/bach1-desc.html`
/// for those who do not see the picture. And what the build of a document makes of the rest is in `_build`.
const ASIDE: [&str; 6] = ["examples", "images", "image", "img", "diagrams", "_build"];

/// Whether an input is a text that has to be whole. A whole repository and an archive have everything that there is, and what
/// suites and engines have is theirs.
fn is_text(input: &Input, pin: &Version) -> bool {
    let is_read =
        input.used_by.iter().any(|line| line == "gen" || line == "coverage") || input.read_by.is_some();
    is_read && (!pin.files.is_empty() || !pin.paths.is_empty())
}

/// What is wrong with the parts of a text: those that are missing without a word in `external.toml`, and the words there about
/// something that nothing names.
pub fn check(input: &Input, pin: &Version, directory: &Path) -> Result<Vec<String>> {
    if !is_text(input, pin) {
        return Ok(Vec::new());
    }
    let Missing { included, linked } = missing(directory)?;
    let missing: BTreeSet<String> = included.into_iter().chain(linked).collect();
    let is_left = |part: &String| input.without.keys().any(|pattern| matches(pattern, part));
    let mut wrong: Vec<String> = Vec::new();
    let left: Vec<String> = missing.iter().filter(|part| !is_left(part)).cloned().collect();
    if !left.is_empty() {
        wrong.push(unsaid(&left));
    }
    for pattern in input.without.keys() {
        if !missing.iter().any(|part| matches(pattern, part)) {
            wrong
                .push(format!("`without` has `{pattern}`, and it names nothing like that which is not here"));
        }
    }
    Ok(wrong)
}

/// What to say of parts that are missing: the first few of them, and how many more there are.
pub fn unsaid(parts: &[String]) -> String {
    const SHOWN: usize = 6;
    let shown: Vec<String> = parts.iter().take(SHOWN).map(|part| format!("`{part}`")).collect();
    let more = parts.len().saturating_sub(SHOWN);
    format!(
        "it names {}{}, which {} not here: pin what belongs to it, and say in `without` why the rest is left out",
        shown.join(", "),
        if more > 0 { format!(" and {more} more") } else { String::new() },
        if parts.len() == 1 { "is" } else { "are" }
    )
}

/// `examples/*` is everything that begins so, `*.txt` everything that ends so, and `index-*.txt` both.
fn matches(pattern: &str, part: &str) -> bool {
    match pattern.split_once('*') {
        Some((start, end)) => {
            part.len() >= start.len() + end.len() && part.starts_with(start) && part.ends_with(end)
        }
        None => pattern == part,
    }
}

/// What the files of a text name as parts of it and is not among them, by its place in the version's directory.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Missing {
    /// By a source.
    pub included: BTreeSet<String>,
    /// By a page.
    pub linked: BTreeSet<String>,
}

pub fn missing(directory: &Path) -> Result<Missing> {
    let files = files(directory)?;
    let names: BTreeSet<&str> = files.iter().filter_map(|file| file.rsplit('/').next()).collect();
    let is_there =
        |stem: &str, kinds: &[&str]| kinds.iter().any(|kind| files.contains(&format!("{stem}.{kind}")));
    // What a build makes: a page has the name of its source, `js-api/index.html` that of `js-api/index.bs`, and below a directory that has a
    // source for its first page, that source says what belongs to it.
    let is_built = |part: &String| {
        let stem = part.rsplit_once('.').map_or(part.as_str(), |(stem, _)| stem);
        let above = Path::new(part).ancestors().filter_map(Path::to_str).filter(|place| !place.is_empty());
        is_there(stem, &SOURCES)
            || above.map(|place| format!("{place}/index")).any(|first| is_there(&first, &SOURCES))
    };
    // A name without an ending is that of a page or of its directory.
    let is_a_page = |part: &String| is_there(part, &PAGES) || is_there(&format!("{part}/index"), &PAGES);
    // A program beside the sources can write one of them: `index-instructions.py`.
    let is_written = |part: &String| part.rsplit_once('.').is_some_and(|(stem, _)| is_there(stem, &["py"]));
    let mut missing = Missing::default();
    for file in &files {
        let kind = extension(file).unwrap_or_default();
        let is_source = SOURCES.contains(&kind.as_str());
        if !is_source && !PAGES.contains(&kind.as_str()) {
            continue;
        }
        let path = directory.join(file);
        let bytes = fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
        let text = String::from_utf8_lossy(&bytes);
        let place = |part: String| beside(file, &part);
        // What a build makes of another file can have that one's name: `_tmp/04.conventions.md`.
        let is_named = |part: &String| names.contains(part.rsplit('/').next().unwrap_or(part));
        let is_aside = |part: &String| part.split('/').rev().skip(1).any(|place| ASIDE.contains(&place));
        let included = included(&text).into_iter().filter_map(place);
        missing.included.extend(
            included.filter(|part| {
                !files.contains(part) && !is_named(part) && !is_aside(part) && !is_written(part)
            }),
        );
        if !is_source {
            let linked = linked(&text).into_iter().filter_map(place);
            missing.linked.extend(linked.filter(|part| {
                !files.contains(part) && !is_built(part) && !is_a_page(part) && !is_aside(part)
            }));
        }
    }
    Ok(missing)
}

/// Every file of a version, by its place in the directory.
fn files(directory: &Path) -> Result<BTreeSet<String>> {
    let mut files = BTreeSet::new();
    let mut open = vec![directory.to_path_buf()];
    while let Some(next) = open.pop() {
        for entry in fs::read_dir(&next).with_context(|| format!("reading {}", next.display()))? {
            let entry = entry?;
            match entry.file_type()?.is_dir() {
                true => open.push(entry.path()),
                false => {
                    let path = entry.path();
                    let name = path.strip_prefix(directory)?.to_str().context("a path is not UTF-8")?;
                    files.insert(name.replace('\\', "/"));
                }
            }
        }
    }
    Ok(files)
}

fn extension(name: &str) -> Option<String> {
    name.rsplit('/').next()?.rsplit_once('.').map(|(_, extension)| extension.to_lowercase())
}

/// The place of what a file names, when that is below the version's directory: other texts are linked from `../`.
fn beside(file: &str, part: &str) -> Option<String> {
    let mut place = PathBuf::from(file);
    place.pop();
    for component in Path::new(part).components() {
        match component {
            Component::Normal(name) => place.push(name),
            Component::CurDir => {}
            Component::ParentDir => {
                if !place.pop() {
                    return None;
                }
            }
            Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    place.to_str().map(|place| place.replace('\\', "/")).filter(|place| !place.is_empty())
}

/// What a source includes, in the ways of those who write standards: Jekyll's `{% include_relative a.md %}`, Bikeshed's
/// `<pre class=include>` and its like with a line `path: a.include`, ReSpec's `<section data-include="a.html">`, ecmarkup's
/// `<emu-import href="a.html">`, AsciiDoc's `include::a.adoc[]`, and `.. include:: a.rst` and `.. toctree::` of reStructuredText.
fn included(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    // What a comment of Jekyll's has is not in the page.
    let mut rest = text;
    while let Some((_, after)) = rest.split_once("{%") {
        let Some((inside, next)) = after.split_once("%}") else { break };
        let mut words = inside.split_whitespace();
        match words.next() {
            Some("include" | "include_relative") => found.extend(words.next().map(str::to_string)),
            Some("comment") => {
                rest = next.split_once("endcomment").map_or("", |(_, next)| next);
                continue;
            }
            _ => {}
        }
        rest = next;
    }
    // Bikeshed's other blocks that take a file: code to show, a page as it is, and data for a table or a list of terms.
    let takes_a_file = |class: String| class.split_whitespace().any(|own| own.starts_with("include"));
    for tag in tags(text) {
        found.extend(tag.attribute("data-include"));
        if tag.name == "emu-import" {
            found.extend(tag.attribute("href"));
        } else if (tag.name == "pre" || tag.name == "xmp") && tag.attribute("class").is_some_and(takes_a_file)
        {
            let inside = tag.after.split(&format!("</{}", tag.name)).next().unwrap_or_default();
            let of_line = |line: &str| line.trim().strip_prefix("path:").map(|path| path.trim().to_string());
            found.extend(inside.lines().filter_map(of_line));
        }
    }
    let of_line = |line: &str| {
        line.strip_prefix("include::").and_then(|rest| rest.split_once('[')).map(|(path, _)| path.to_string())
    };
    found.extend(text.lines().filter_map(of_line));
    found.extend(in_directives(text));
    // `{{ … }}` is filled in by a program.
    found.retain(|part| !part.contains(['{', '}']) && !is_elsewhere(part));
    found
}

/// What the directives of reStructuredText name: the file of `.. include::`, and the documents that a `.. toctree::` lists, each on a line of
/// its own that is indented, with a title before it or without one, and without the ending of its file.
fn in_directives(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut lines = text.lines().peekable();
    while let Some(line) = lines.next() {
        for directive in [".. include::", ".. literalinclude::"] {
            found.extend(line.trim_start().strip_prefix(directive).map(|path| path.trim().to_string()));
        }
        if !line.trim_start().starts_with(".. toctree::") {
            continue;
        }
        while let Some(next) = lines.next_if(|next| next.trim().is_empty() || next.starts_with([' ', '\t'])) {
            let next = next.trim();
            if next.is_empty() || next.starts_with(':') {
                continue;
            }
            let document =
                next.strip_suffix('>').and_then(|next| next.rsplit_once('<')).map_or(next, |(_, own)| own);
            // Another place on the web has its address, and a pattern is for whatever is there.
            if !is_elsewhere(document) && document != "self" && !document.contains('*') {
                found.push(format!("{}.rst", document.trim_end_matches(".rst")));
            }
        }
    }
    found
}

/// The pages and the data that a page links, without what is somewhere else. A server gives a page for a name without an ending too, and for
/// that of a directory: `chapter2`, `chapter2/`.
fn linked(text: &str) -> BTreeSet<String> {
    let links = tags(text).filter(|tag| matches!(tag.name.as_str(), "a" | "link" | "iframe" | "object"));
    let address = |tag: Tag<'_>| ["href", "src", "data"].iter().find_map(|name| tag.attribute(name));
    let path = |link: String| decoded(link.split(['#', '?']).next().unwrap_or_default().trim());
    let is_part = |link: &String| {
        let last = link.trim_end_matches('/').rsplit('/').next().unwrap_or_default();
        let is_a_page = extension(last).is_none_or(|own| PARTS.contains(&own.as_str()));
        !is_elsewhere(link) && !last.is_empty() && last != "." && last != ".." && is_a_page
    };
    links.filter_map(address).map(path).filter(is_part).collect()
}

/// An address without its `%20`.
fn decoded(address: &str) -> String {
    let mut bytes = Vec::new();
    let mut rest = address.as_bytes();
    while let [first, after @ ..] = rest {
        let code = after.get(..2).and_then(|two| u8::from_str_radix(std::str::from_utf8(two).ok()?, 16).ok());
        let (byte, next) = match code {
            Some(byte) if *first == b'%' => (byte, &after[2..]),
            _ => (*first, after),
        };
        bytes.push(byte);
        rest = next;
    }
    String::from_utf8_lossy(&bytes).into_owned()
}

/// An address of its own, or one from the root of the server: `https://…`, `data:…`, `/images/a.svg`.
fn is_elsewhere(link: &str) -> bool {
    let scheme = link.split_once(':').map(|(scheme, _)| scheme);
    let is_scheme = |scheme: &str| {
        !scheme.is_empty() && scheme.chars().all(|c| c.is_ascii_alphanumeric() || "+.-".contains(c))
    };
    link.is_empty() || link.starts_with('/') || scheme.is_some_and(is_scheme)
}

/// A start tag of a page.
struct Tag<'a> {
    name: String,
    attributes: Vec<(String, String)>,
    /// The page behind the tag.
    after: &'a str,
}

impl Tag<'_> {
    fn attribute(&self, name: &str) -> Option<String> {
        self.attributes.iter().find(|(own, _)| own == name).map(|(_, value)| value.clone())
    }
}

/// The attributes at the beginning of this, and what is behind the `>` that ends their tag, as HTML reads them (§13.2.5): only a quotation
/// mark right after a `=` begins a value that ends with one, and `it's` in a value without them is a word.
fn attributes(text: &str) -> Option<(Vec<(String, String)>, &str)> {
    let mut found = Vec::new();
    let mut rest = text;
    loop {
        rest = rest.trim_start_matches(|c: char| c.is_ascii_whitespace() || c == '/');
        if let Some(after) = rest.strip_prefix('>') {
            return Some((found, after));
        }
        // A `=` can begin a name.
        let first = rest.chars().next()?.len_utf8();
        let is_end = |c: char| c.is_ascii_whitespace() || matches!(c, '/' | '>' | '=');
        let (name, after) = rest.split_at(first + rest[first..].find(is_end)?);
        rest = after.trim_start_matches(|c: char| c.is_ascii_whitespace());
        let mut value = "";
        if let Some(after) = rest.strip_prefix('=') {
            let after = after.trim_start_matches(|c: char| c.is_ascii_whitespace());
            (value, rest) = match after.chars().next()? {
                mark @ ('"' | '\'') => after[1..].split_once(mark)?,
                _ => after.split_at(after.find(|c: char| c.is_ascii_whitespace() || c == '>')?),
            };
        }
        found.push((name.to_lowercase(), value.replace("&amp;", "&")));
    }
}

/// The start tags of a page, without those in comments, scripts and styles.
fn tags(text: &str) -> impl Iterator<Item = Tag<'_>> {
    let mut rest = text;
    std::iter::from_fn(move || {
        loop {
            let at = rest.find('<')?;
            rest = &rest[at + 1..];
            if let Some(comment) = rest.strip_prefix("!--") {
                rest = comment.split_once("-->").map_or("", |(_, after)| after);
                continue;
            }
            let name: String = rest.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '-').collect();
            // Only a letter begins one: `if x <10 then` has none.
            if !name.starts_with(|c: char| c.is_ascii_alphabetic()) {
                continue;
            }
            let (attributes, after) = attributes(&rest[name.len()..])?;
            let name = name.to_lowercase();
            rest = after;
            if name == "script" || name == "style" {
                rest = after.split_once(&format!("</{name}")).map_or("", |(_, after)| after);
            }
            return Some(Tag { name, attributes, after });
        }
    })
}

#[cfg(test)]
mod tests {
    use versions::{DEFAULT_SET, Versions};

    use super::*;
    use crate::repo::Repo;

    fn input(fields: &str) -> Input {
        let external = format!(
            "[demo]\ntitle = \"Demo\"\n{fields}\nlatest = {{ fixed = \"a demo\" }}\n[demo.versions.1]\n\
             files = {{ \"spec.html\" = \"https://example.com/\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n",
            "0".repeat(64)
        );
        let versions = Versions::parse(Path::new("."), &external, "[latest]\ndemo = \"1\"\n").unwrap();
        versions.inputs().next().unwrap().1.clone()
    }

    /// spec 003 FR7: a text says what belongs to it, by what its sources include and what its pages link beside them, and what is
    /// not here is told, unless `without` says why; a word there about something that nobody names is wrong too.
    #[test]
    fn texts_are_whole() {
        let root = std::env::temp_dir().join(format!("lean-web-whole-{}", std::process::id()));
        fs::create_dir_all(root.join("parts")).unwrap();
        let page = "<!doctype html><!-- <a href=\"old.html\"> --><script>'<a href=\"no.html\">'</script>\
            <a href=\"two.html#one\">2</a> <a title=\"a > b\" href='parts/three.html?x'>3</a> <a href=four.txt>4</a>\
            <a href=\"https://example.com/five.html\">5</a> <a href=\"/six.html\">6</a> <a href=\"../seven.html\">7</a>\
            <a href=\"#eight\">8</a> <img src=\"nine.svg\"> <a href=\"spec.html\">this</a> <a href=\"ten\">10</a>\
            <a href=\"parts/source.html\">built</a> <a href=\"examples/one.html\">an example</a>\
            <a href=\"built/\">a directory of sources</a> <a href=\"built/more/\">in it</a> <a href=\"parts/three\">3</a>";
        let source = "{% include_relative a.md %}\n{% include_relative _tmp/b.md %}\n{% comment %}{% include c.md %}{% endcomment %}\n\
            <pre class=include>\npath: d.include\nmacros: true\n</pre>\n<emu-import href=\"e.html\"></emu-import>\ninclude::f.adoc[]\n\
            <pre class=include>\npath: _build/all.html\n</pre>\n<a href=\"notes.txt\">notes</a>\n";
        let write = |name: &str, text: &str| fs::write(root.join(name), text).unwrap();
        write("spec.html", page);
        write("parts/three.html", "<a href=\"../two.html\">back</a><a href=\"index-1.txt\">data</a>");
        write("parts/source.md", source);
        write("b.md", "");
        fs::create_dir_all(root.join("built")).unwrap();
        write("built/index.rst", ".. toctree::\n\n   listed\n   written\n");
        write("built/written.py", "");
        let all = |parts: &[&str]| parts.iter().map(|part| part.to_string()).collect::<BTreeSet<String>>();
        let expected = Missing {
            included: all(&[
                "built/listed.rst",
                "parts/a.md",
                "parts/d.include",
                "parts/e.html",
                "parts/f.adoc",
            ]),
            linked: all(&["four.txt", "parts/index-1.txt", "ten", "two.html"]),
        };
        assert_eq!(missing(&root).unwrap(), expected);

        let check = |fields: &str| {
            let input = input(fields);
            check(&input, &input.versions["1"], &root).unwrap()
        };
        let wrong = check("used-by = [\"coverage\"]");
        assert!(
            wrong.len() == 1 && wrong[0].starts_with("it names `built/listed.rst`, `four.txt`, "),
            "{wrong:?}"
        );
        assert!(wrong[0].contains(" and 3 more, which are not here"), "{wrong:?}");
        let but_one = "without = { \"parts/*\" = \"examples\", \"four.txt\" = \"another text\", \"built/*\" = \"old\", ten = \"old\" }";
        let wrong = check(&format!("used-by = [\"coverage\"]\n{but_one}"));
        assert_eq!(
            wrong,
            [
                "it names `two.html`, which is not here: pin what belongs to it, and say in `without` why the rest is left out"
            ]
        );
        let more = but_one.replace(" }", ", \"two.html\" = \"old\", \"*.pdf\" = \"x\" }");
        let wrong = check(&format!("used-by = [\"coverage\"]\n{more}"));
        assert_eq!(wrong, ["`without` has `*.pdf`, and it names nothing like that which is not here"]);
        // What a suite has is the suite's.
        assert!(check("used-by = [\"conformance demo\"]").is_empty());
        fs::remove_dir_all(&root).unwrap();
    }

    /// spec 003 FR7: links without an ending, and the ways of Bikeshed, ReSpec and reStructuredText to have another file in a page.
    #[test]
    fn parts_are_named_in_many_ways() {
        let linked = |text: &str| linked(text).into_iter().collect::<Vec<String>>();
        for (text, expected) in [
            // A chapter's page or its directory; a name with a full stop is no ending when what follows is no kind of file.
            ("<a href=chapter2>2</a>", &["chapter2"][..]),
            ("<a href=\"chapter2/\">2</a>", &["chapter2/"]),
            ("<a href=\"./chapter2/#a\">2</a>", &["./chapter2/"]),
            ("<a href=\"part%201.html\">1</a>", &["part 1.html"]),
            ("<p title=it's>one</p><a href=\"two.html\">2</a>", &["two.html"]),
            ("<br/class=a><a/href=\"three.html\">3</a>", &["three.html"]),
            ("if x <10 then <a href=\"five.rng\">5</a>", &["five.rng"]),
            ("<a download/href=\"four.html\">4</a>", &["four.html"]),
            (
                "<a href=\"mailto:a@b.org\">m</a><a href=\"\">here</a><a href=\"?a=b\">query</a><a href=\"..\">up</a>",
                &[],
            ),
            ("<a href=\"a.svg\">picture</a><a href=\"b.zip\">all</a>", &[]),
        ] {
            assert_eq!(linked(text), expected, "{text}");
        }
        for (text, expected) in [
            ("<pre class=include-code>\npath: a.idl\n</pre>", &["a.idl"][..]),
            ("<pre class=\"include-raw\">\npath: b.html\n</pre>", &["b.html"]),
            ("<xmp class=include>\npath: c.include\n</xmp>", &["c.include"]),
            ("<section data-include=\"d.html\"></section>", &["d.html"]),
            ("<div data-include=e.md data-include-format=markdown></div>", &["e.md"]),
            (".. include:: f.rst\n", &["f.rst"]),
            ("   .. literalinclude:: code/f.ml\n", &["code/f.ml"]),
            (".. toctree::\n   self\n   chapter/*\n   k\n", &["k.rst"]),
            (
                ".. toctree::\n   :maxdepth: 2\n\n   g/index\n   h\n\nText\n   not/this\n",
                &["g/index.rst", "h.rst"],
            ),
            (".. toctree::\n\n   A title <i>\n   https://example.com/\n", &["i.rst"]),
        ] {
            assert_eq!(included(text), expected, "{text}");
        }
    }

    /// spec 003 FR7: every text that is pinned, and is here, is all of it.
    #[test]
    fn pinned_texts_are_whole() {
        let repo = Repo::find().unwrap();
        let versions = Versions::load(&repo.root).unwrap();
        let set = versions.set(DEFAULT_SET).unwrap();
        let mut wrong = Vec::new();
        for (name, version, pin) in set.picks() {
            let input = versions.inputs().find(|(own, _)| *own == name).unwrap().1;
            let directory = versions.directory(name, version);
            if directory.is_dir() {
                wrong.extend(
                    check(input, pin, &directory).unwrap().into_iter().map(|why| format!("{name}: {why}")),
                );
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }
}
