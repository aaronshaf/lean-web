#![forbid(unsafe_code)]
//! Every upstream input, its versions, and the version sets that pick one of each (spec 003 FR7,
//! FR12). This is the one place that answers "which version of this input, and where is it": no
//! tool reads `external.toml` or `versions.toml` by itself.
//!
//! ```no_run
//! # fn main() -> anyhow::Result<()> {
//! let versions = versions::Versions::load(std::path::Path::new("."))?;
//! let latest = versions.set("latest")?;
//! let spec = latest.directory("ecma262")?.join("spec.html");
//! # Ok(())
//! # }
//! ```

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use serde::Deserialize;

/// The set that every command uses unless told otherwise (spec 003 FR12).
pub const DEFAULT_SET: &str = "latest";

/// `external.toml` and `versions.toml`, read and checked against each other.
#[derive(Clone, Debug)]
pub struct Versions {
    root: PathBuf,
    inputs: BTreeMap<String, Input>,
    sets: BTreeMap<String, Picks>,
}

/// A set of `versions.toml`.
#[derive(Clone, Debug, Default, Deserialize)]
struct Picks {
    /// The versions that the profiles have where that is another one: an engine brings its own Unicode, and answers by
    /// it until its next release does.
    #[serde(default)]
    profiles: BTreeMap<String, String>,
    #[serde(flatten)]
    inputs: BTreeMap<String, String>,
}

/// One upstream input: a table of `external.toml`.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Input {
    pub title: String,
    /// The `cargo xtask` command lines that read it. `fetch` brings the inputs of the commands
    /// that exist.
    #[serde(default)]
    pub used_by: Vec<String>,
    /// `people`, for a text that nobody but people read: `fetch` brings it when it is named.
    pub read_by: Option<String>,
    /// How long its server keeps a version, when that is not for good. Then a version may be gone, and what uses
    /// it says that it goes without.
    pub kept_for: Option<String>,
    /// What a text names as a part of it and is not in the version's directory, and why: `examples/*`.
    #[serde(default)]
    pub without: BTreeMap<String, String>,
    pub latest: Latest,
    pub versions: BTreeMap<String, Version>,
}

/// How to find an input's newest published version: a listing, and what a version looks like in it.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case", untagged)]
pub enum Latest {
    /// A web page; the newest version is the greatest that `pattern` matches.
    Page { page: String, pattern: String },
    /// The tags of a git repository; the same.
    Tags { tags: String, pattern: String },
    /// An input without releases: the newest commit of a git repository, on its main branch or on the one named.
    Head { head: String, branch: Option<String> },
    /// An input that never changes, and why: a new edition of it is another input.
    Fixed { fixed: String },
}

/// One version of an input: where it comes from and how to know it is the right one.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Version {
    /// A git repository; `commit` is the commit.
    pub git: Option<String>,
    pub commit: Option<String>,
    /// The parts of the repository to take; all of it without any.
    #[serde(default)]
    pub paths: Vec<String>,
    /// Files to download, by the name each gets in the version's directory.
    #[serde(default)]
    pub files: BTreeMap<String, String>,
    /// Archives (`tar`, compressed or not, or `zip`) to download, by the directory each is unpacked in.
    #[serde(default)]
    pub archives: BTreeMap<String, String>,
    /// The SHA-256 of what is in the version's directory, as `cargo xtask fetch` computes it.
    pub hash: String,
    pub license: String,
}

/// One version of every input.
#[derive(Clone, Copy, Debug)]
pub struct VersionSet<'a> {
    versions: &'a Versions,
    pub name: &'a str,
    picks: &'a Picks,
}

impl Versions {
    /// Read both files at the root of the checkout.
    pub fn load(root: &Path) -> Result<Versions> {
        let read =
            |name: &str| std::fs::read_to_string(root.join(name)).with_context(|| format!("reading {name}"));
        Versions::parse(root, &read("external.toml")?, &read("versions.toml")?)
    }

    /// Read both files from their text.
    pub fn parse(root: &Path, external: &str, sets: &str) -> Result<Versions> {
        let inputs = toml::from_str(external).context("reading external.toml")?;
        let sets = toml::from_str(sets).context("reading versions.toml")?;
        let versions = Versions { root: root.to_path_buf(), inputs, sets };
        versions.check()?;
        Ok(versions)
    }

    fn check(&self) -> Result<()> {
        for (name, input) in &self.inputs {
            ensure!(is_plain(name), "external.toml: `{name}` cannot be a directory name");
            match &input.read_by {
                None => ensure!(!input.used_by.is_empty(), "external.toml: {name} is used by no command"),
                Some(who) => ensure!(
                    who == "people" && input.used_by.is_empty(),
                    "external.toml: {name} is `read-by = \"people\"`, or `used-by` commands"
                ),
            }
            if let Latest::Fixed { fixed } = &input.latest {
                ensure!(!fixed.trim().is_empty(), "external.toml: {name} is fixed, and does not say why");
            }
            for (part, why) in &input.without {
                ensure!(
                    !why.trim().is_empty(),
                    "external.toml: {name} is without `{part}`, and does not say why"
                );
            }
            ensure!(!input.versions.is_empty(), "external.toml: {name} has no version");
            for (version, pin) in &input.versions {
                ensure!(is_plain(version), "external.toml: {name} `{version}` cannot be a directory name");
                pin.check().with_context(|| format!("external.toml: {name} {version}"))?;
            }
        }
        ensure!(
            self.sets.contains_key(DEFAULT_SET),
            "versions.toml has no set `{DEFAULT_SET}` (spec 003 FR12)"
        );
        for (set, picks) in &self.sets {
            for (input, version) in picks.inputs.iter().chain(&picks.profiles) {
                let known = self.inputs.get(input).is_some_and(|i| i.versions.contains_key(version));
                ensure!(
                    known,
                    "versions.toml: {set} picks {input} {version}, which external.toml does not have"
                );
            }
            for input in self.inputs.keys() {
                ensure!(picks.inputs.contains_key(input), "versions.toml: {set} picks no version of {input}");
            }
        }
        Ok(())
    }

    pub fn inputs(&self) -> impl Iterator<Item = (&str, &Input)> {
        self.inputs.iter().map(|(name, input)| (name.as_str(), input))
    }

    pub fn sets(&self) -> impl Iterator<Item = VersionSet<'_>> {
        self.sets.iter().map(|(name, picks)| VersionSet { versions: self, name, picks })
    }

    pub fn set(&self, name: &str) -> Result<VersionSet<'_>> {
        self.sets().find(|s| s.name == name).with_context(|| {
            let names: Vec<&str> = self.sets.keys().map(String::as_str).collect();
            format!("no version set `{name}` in versions.toml; there is {}", names.join(", "))
        })
    }

    /// Every version of an input that `external.toml` keeps, whatever the sets pick, with where it is
    /// after `cargo xtask fetch`: for what works on all of them, such as the transcribed editions. One that is not there is given too, for not
    /// all of them are needed; one that is there and is not what is pinned is an error.
    pub fn every(&self, input: &str) -> Result<Vec<(&str, PathBuf)>> {
        let found =
            self.inputs.get(input).with_context(|| format!("external.toml has no input `{input}`"))?;
        let of = |version: &String| -> Result<PathBuf> {
            Ok(self.if_there(input, version)?.unwrap_or(self.directory(input, version)))
        };
        found.versions.keys().map(|version| Ok((version.as_str(), of(version)?))).collect()
    }

    /// Where a version is, for whoever can do without one that has not been fetched: none then, and an error when what is there is something
    /// else than what is pinned.
    pub fn if_there(&self, input: &str, version: &str) -> Result<Option<PathBuf>> {
        self.directory(input, version).is_dir().then(|| self.fetched(input, version)).transpose()
    }

    /// Where a version of an input is after `cargo xtask fetch`: `external/<input>/<version>`.
    pub fn directory(&self, input: &str, version: &str) -> PathBuf {
        self.root.join("external").join(input).join(version)
    }

    /// The same for whoever reads it: an error when it has not been fetched, and when what is there is something else than what is pinned.
    /// A pin can change under the same version, when files are added to it, and then the old copy is still there.
    pub fn fetched(&self, input: &str, version: &str) -> Result<PathBuf> {
        let pin = self.inputs.get(input).and_then(|found| found.versions.get(version));
        let pin = pin.with_context(|| format!("external.toml has no version {version} of `{input}`"))?;
        let directory = self.directory(input, version);
        ensure!(directory.is_dir(), "{input} {version} is not fetched; run `cargo xtask fetch {input}`");
        ensure!(
            stamp(&directory).is_some_and(|hash| hash == pin.hash),
            "{input} {version} is here, but not as external.toml pins it; run `cargo xtask fetch {input}`"
        );
        Ok(directory)
    }
}

/// The file beside a version's directory that has the hash of what was brought there.
pub fn stamp_path(directory: &Path) -> PathBuf {
    let mut name = directory.file_name().unwrap_or_default().to_os_string();
    name.push(".sha256");
    directory.with_file_name(name)
}

/// The hash of what was brought to a version's directory; none if nobody has looked.
pub fn stamp(directory: &Path) -> Option<String> {
    let hash = std::fs::read_to_string(stamp_path(directory)).ok()?;
    directory.is_dir().then(|| hash.trim().to_string())
}

impl<'a> VersionSet<'a> {
    /// The version of `input` this set picks.
    pub fn version(&self, input: &str) -> Result<&'a str> {
        let version = self.picks.inputs.get(input);
        version.map(String::as_str).with_context(|| format!("external.toml has no input `{input}`"))
    }

    /// The version of `input` that the profiles of this set have: the set's own, or the one that the engines bring
    /// (`[<set>.profiles]`).
    pub fn version_of_profiles(&self, input: &str) -> Result<&'a str> {
        self.picks.profiles.get(input).map_or_else(|| self.version(input), |version| Ok(version))
    }

    /// Where the set's version is after `cargo xtask fetch`. An error if it is not there as it is pinned.
    pub fn directory(&self, input: &str) -> Result<PathBuf> {
        self.versions.fetched(input, self.version(input)?)
    }

    /// The same for whoever can do without it: none when it has not been fetched.
    pub fn if_there(&self, input: &str) -> Result<Option<PathBuf>> {
        self.versions.if_there(input, self.version(input)?)
    }

    /// Where the profiles' version is.
    pub fn directory_of_profiles(&self, input: &str) -> Result<PathBuf> {
        self.versions.fetched(input, self.version_of_profiles(input)?)
    }

    /// Every input with the version this set picks, and with the one that its profiles have where that is another.
    pub fn picks(&self) -> impl Iterator<Item = (&'a str, &'a str, &'a Version)> {
        let Picks { inputs: own, profiles } = self.picks;
        let of_profiles = profiles.iter().filter(|(input, version)| own.get(*input) != Some(*version));
        self.pins(own.iter().chain(of_profiles))
    }

    /// Every input once, with the version this set picks for itself.
    pub fn own(&self) -> impl Iterator<Item = (&'a str, &'a str, &'a Version)> {
        self.pins(self.picks.inputs.iter())
    }

    fn pins(
        &self,
        picked: impl Iterator<Item = (&'a String, &'a String)>,
    ) -> impl Iterator<Item = (&'a str, &'a str, &'a Version)> {
        let inputs = &self.versions.inputs;
        picked
            .map(move |(input, version)| (input.as_str(), version.as_str(), &inputs[input].versions[version]))
    }
}

impl Version {
    fn check(&self) -> Result<()> {
        match (&self.git, &self.commit) {
            (Some(_), Some(commit)) => ensure!(is_hex(commit, 40), "`{commit}` is not a full commit hash"),
            (None, None) => ensure!(self.paths.is_empty(), "`paths` without `git`"),
            _ => bail!("`git` and `commit` go together"),
        }
        let sources = usize::from(self.git.is_some()) + self.files.len() + self.archives.len();
        ensure!(sources > 0, "nothing to fetch: no `git`, `files` or `archives`");
        let mut names = self.files.keys().chain(self.archives.keys());
        ensure!(names.all(|name| is_plain(name)), "the name of a file or an archive is one path component");
        let urls = self.git.iter().chain(self.files.values()).chain(self.archives.values());
        for url in urls {
            ensure!(url.starts_with("https://"), "`{url}` is not an https address");
        }
        let hash = self.hash.strip_prefix("sha256:");
        ensure!(hash.is_some_and(|h| is_hex(h, 64)), "`{}` is not `sha256:` and 64 hex digits", self.hash);
        ensure!(!self.license.trim().is_empty(), "no license");
        Ok(())
    }
}

fn is_hex(text: &str, length: usize) -> bool {
    text.len() == length && text.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// One path component, without surprises on any system.
fn is_plain(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('.')
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
}

#[cfg(test)]
mod tests {
    use super::*;

    const EXTERNAL: &str = r#"
        [spec]
        title = "A spec"
        used-by = ["gen"]
        latest = { tags = "https://example.com/spec", pattern = "refs/tags/es{version}" }
        [spec.versions.es2026]
        git = "https://example.com/spec"
        commit = "0123456789012345678901234567890123456789"
        hash = "sha256:0123456789012345678901234567890123456789012345678901234567890123"
        license = "MIT"
        [spec.versions.es2025]
        files = { "spec.html" = "https://example.com/2025.html" }
        hash = "sha256:0123456789012345678901234567890123456789012345678901234567890123"
        license = "MIT"
    "#;
    const SETS: &str = "latest = { spec = \"es2026\" }\nold = { spec = \"es2025\" }\n";

    fn parse(external: &str, sets: &str) -> Result<Versions> {
        Versions::parse(Path::new("/checkout"), external, sets)
    }

    /// spec 003 FR12, FR16: `latest` always exists, in this repository's files and by rule.
    #[test]
    fn versions_toml_has_latest() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let versions = Versions::load(&root).unwrap();
        assert_eq!(versions.set(DEFAULT_SET).unwrap().name, "latest");
        assert!(parse(EXTERNAL, "old = { spec = \"es2025\" }").is_err());
    }

    /// spec 003 FR12, FR16: a set picks one version of every input, and only versions that are listed.
    #[test]
    fn sets_pick_every_input() {
        let versions = parse(EXTERNAL, SETS).unwrap();
        assert_eq!(versions.set("latest").unwrap().version("spec").unwrap(), "es2026");
        assert_eq!(versions.set("old").unwrap().version("spec").unwrap(), "es2025");
        assert!(versions.set("older").is_err());
        for sets in
            ["latest = {}", "latest = { spec = \"es2024\" }", "latest = { spec = \"es2026\", x = \"1\" }"]
        {
            assert!(parse(EXTERNAL, sets).is_err(), "`{sets}` was accepted");
        }
    }

    /// spec 003 FR7, FR16: an input can be a text that people read and no command does, and one that never changes.
    #[test]
    fn texts_are_for_people_and_can_be_fixed() {
        let external = EXTERNAL.replace("used-by = [\"gen\"]", "read-by = \"people\"");
        let tags = "{ tags = \"https://example.com/spec\", pattern = \"refs/tags/es{version}\" }";
        let versions =
            parse(&external.replace(tags, "{ fixed = \"an RFC does not change\" }"), SETS).unwrap();
        let (_, spec) = versions.inputs().next().unwrap();
        assert!(spec.used_by.is_empty() && spec.read_by.as_deref() == Some("people"));
        assert!(matches!(&spec.latest, Latest::Fixed { fixed } if fixed == "an RFC does not change"));
        // A text that a branch of a repository publishes (`gh-pages`) is as new as that branch.
        let versions = parse(
            &external.replace(tags, "{ head = \"https://example.com/spec\", branch = \"gh-pages\" }"),
            SETS,
        );
        let versions = versions.unwrap();
        let (_, spec) = versions.inputs().next().unwrap();
        assert!(matches!(&spec.latest, Latest::Head { branch: Some(branch), .. } if branch == "gh-pages"));
    }

    /// spec 003 FR12, FR16: a set has one version of an input, and can have another one for the profiles, whose engines
    /// bring their own; both are fetched.
    #[test]
    fn profiles_have_versions_of_their_own() {
        let versions =
            parse(EXTERNAL, "[latest]\nspec = \"es2026\"\n[latest.profiles]\nspec = \"es2025\"\n").unwrap();
        let set = versions.set("latest").unwrap();
        assert_eq!(
            (set.version("spec").unwrap(), set.version_of_profiles("spec").unwrap()),
            ("es2026", "es2025")
        );
        let picked: Vec<_> = set.picks().map(|(input, version, _)| (input, version)).collect();
        assert_eq!(picked, [("spec", "es2026"), ("spec", "es2025")]);
        // Who reads a text once, to count it for example, takes the set's own.
        let own: Vec<_> = set.own().map(|(input, version, _)| (input, version)).collect();
        assert_eq!(own, [("spec", "es2026")]);
        let same = parse(EXTERNAL, SETS).unwrap();
        assert_eq!(same.set("latest").unwrap().version_of_profiles("spec").unwrap(), "es2026");
        assert_eq!(same.set("latest").unwrap().picks().count(), 1);
        for profiles in ["spec = \"es2024\"", "other = \"es2025\""] {
            let sets = format!("[latest]\nspec = \"es2026\"\n[latest.profiles]\n{profiles}\n");
            assert!(parse(EXTERNAL, &sets).is_err(), "`{profiles}` was accepted");
        }
    }

    /// spec 003 FR7, FR16: every version says where it comes from, its exact commit or address, its hash
    /// and its license.
    #[test]
    fn incomplete_pins_are_refused() {
        assert!(parse(EXTERNAL, SETS).is_ok());
        for (from, to) in [
            ("license = \"MIT\"", ""),
            ("license = \"MIT\"", "license = \"\""),
            ("commit = \"0123456789012345678901234567890123456789\"", ""),
            ("commit = \"0123456789", "commit = \"main"),
            ("sha256:0123", "sha256:"),
            ("https://example.com/2025.html", "http://example.com/2025.html"),
            ("\"spec.html\"", "\"../spec.html\""),
            ("used-by = [\"gen\"]", "used-by = []"),
            ("used-by = [\"gen\"]", "read-by = \"nobody\""),
            ("used-by = [\"gen\"]", "used-by = [\"gen\"]\nread-by = \"people\""),
            (
                "{ tags = \"https://example.com/spec\", pattern = \"refs/tags/es{version}\" }",
                "{ fixed = \" \" }",
            ),
            ("title =", "titel ="),
            ("used-by = [\"gen\"]", "used-by = [\"gen\"]\nwithout = { \"a.html\" = \"\" }"),
        ] {
            assert!(EXTERNAL.contains(from), "no `{from}`");
            assert!(parse(&EXTERNAL.replacen(from, to, 1), SETS).is_err(), "`{from}` → `{to}` was accepted");
        }
    }

    /// spec 003 FR7: a version is in `external/<input>/<version>/`, and using one that was not
    /// fetched says how to fetch it.
    #[test]
    fn versions_have_directories() {
        let versions = parse(EXTERNAL, SETS).unwrap();
        assert_eq!(versions.directory("spec", "es2025"), Path::new("/checkout/external/spec/es2025"));
        let every: Vec<_> = versions.every("spec").unwrap().into_iter().map(|(version, _)| version).collect();
        assert_eq!(every, ["es2025", "es2026"]);
        assert!(versions.every("other").is_err());
        let missing = versions.set("latest").unwrap().directory("spec").unwrap_err().to_string();
        assert!(missing.contains("cargo xtask fetch spec"), "{missing}");
    }

    /// spec 003 FR7: nobody reads what is something else than what is pinned, or what nobody has looked at. The same version can be pinned
    /// again with more files, and the old copy stays until it is fetched.
    #[test]
    fn what_is_read_is_what_is_pinned() {
        let root = std::env::temp_dir().join(format!("lean-web-versions-{}", std::process::id()));
        let versions = Versions::parse(&root, EXTERNAL, SETS).unwrap();
        let read = || versions.set("latest").unwrap().directory("spec").map_err(|why| why.to_string());
        assert!(read().unwrap_err().contains("is not fetched"));
        assert_eq!(versions.set("latest").unwrap().if_there("spec").unwrap(), None);
        let directory = versions.directory("spec", "es2026");
        std::fs::create_dir_all(&directory).unwrap();
        let pinned = &versions.inputs().next().unwrap().1.versions["es2026"].hash;
        let old = format!("sha256:{}", "f".repeat(64));
        for (stamped, is_read) in [(None, false), (Some(&old), false), (Some(pinned), true)] {
            if let Some(hash) = stamped {
                std::fs::write(stamp_path(&directory), format!("{hash}\n")).unwrap();
            }
            assert_eq!(versions.every("spec").is_ok(), is_read);
            // Who can do without it is told as well.
            assert_eq!(
                versions.set("latest").unwrap().if_there("spec").is_ok_and(|there| there.is_some()),
                is_read
            );
            match read() {
                Ok(there) => assert!(is_read && there == directory),
                Err(why) => assert!(!is_read && why.contains("cargo xtask fetch spec"), "{why}"),
            }
        }
        std::fs::remove_dir_all(&root).unwrap();
    }
}
