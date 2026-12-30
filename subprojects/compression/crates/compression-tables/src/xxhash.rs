//! The description of the xxHash digest algorithms, whole (spec 062 FR18): its constants, the default secret, and all of its code as Lean.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;
use units::sentences::Form;

use crate::lean::{Module, list};
use crate::pseudo::{Block, Expr, Program, Statement, Ty, blocks, constants};
use crate::reasons::*;

/// The Lean files, by their names in the directory.
pub fn files(text: &mut Reading) -> Result<Vec<(String, String)>> {
    let module = |name: &'static str, about| {
        Module::new("XxHash", name, "xxhash", about).within(name).import("Compression.XxHash.Words")
    };
    // What the signs mean that `pseudo` reads.
    for sentence in [
        "+: denotes modular addition",
        "-: denotes modular subtraction",
        "*: denotes modular multiplication",
        "Exception: In XXH3, if it is in the form (u128)x * (u128)y, it denotes 64-bit by 64-bit normal multiplication into a full 128-bit result.",
        "X <<< s: denotes the value obtained by circularly shifting (rotating) X left by s bit positions.",
        "X >> s: denotes the value obtained by shifting X right by s bit positions.",
        "X << s: denotes the value obtained by shifting X left by s bit positions.",
        "X xor Y: denotes the bit-wise XOR of X and Y (same width).",
        "X | Y: denotes the bit-wise OR of X and Y (same width).",
        "~X: denotes the bit-wise negation of X.",
    ] {
        text.says("§1.1", sentence)?;
    }
    let mut small = module("Xxh32", "XXH32 ([XXHASH], 2).");
    small.put("\nopen Compression.XxHash\n");
    words(
        text,
        &mut small,
        &["§2.1", "§2.2", "§2.2.1", "§2.3", "§2.4", "§2.5", "§2.6", "§2.7", "§2.8"],
        Ty::U32,
    )?;
    let mut large = module("Xxh64", "XXH64 ([XXHASH], 3).");
    large.put("\nopen Compression.XxHash\n");
    words(
        text,
        &mut large,
        &["§3.1", "§3.2", "§3.2.1", "§3.3", "§3.4", "§3.5", "§3.6", "§3.7", "§3.8"],
        Ty::U64,
    )?;
    let mut third = module("Xxh3", "XXH3 ([XXHASH], 4 to 7).");
    third.put("\nopen Compression.XxHash\n");
    xxh3(text, &mut third)?;
    left_out(text)?;
    Ok(vec![small.file(), large.file(), third.file()])
}

/// The next block of code of a section.
fn code(text: &mut Reading, section: &str) -> Result<String> {
    Ok(text.next(section, Form::Code)?.text())
}

/// The functions of the next block of code.
fn functions(text: &mut Reading, section: &str) -> Result<Vec<Block>> {
    blocks(&code(text, section)?).with_context(|| section.to_string())
}

/// The next block of code, which has no function: its statements, as the body of one with these parameters.
fn statements(text: &mut Reading, section: &str, parameters: &[&str]) -> Result<Block> {
    let [own] = &functions(text, section)?[..] else { bail!("{section} has several functions") };
    ensure!(own.name.is_none(), "{section} has the function {:?}", own.name);
    Ok(Block { parameters: parameters.iter().map(|name| (name.to_string(), None)).collect(), ..own.clone() })
}

/// The first statement that gives a name a value declares it.
fn declared(mut block: Block, ty: Ty) -> Result<Block> {
    let first =
        block.body.iter_mut().find(|own| !matches!(own, Statement::Comment(_))).context("no statement")?;
    let Statement::Assign(Expr::Name(name), value) = first else { bail!("{first:?} gives no value") };
    *first = Statement::Declare(Some(ty), name.clone(), None, value.clone());
    Ok(block)
}

fn put_constants(
    text: &mut Reading,
    section: &str,
    about: &str,
    out: &mut Module,
    program: &mut Program,
) -> Result<()> {
    for (name, ty, value) in constants(&code(text, section)?)? {
        out.define(&name, about, ty.lean(), &value);
        program.constants.insert(name, ty);
    }
    Ok(())
}

/// XXH32 and XXH64, which have the same sections.
fn words(text: &mut Reading, out: &mut Module, sections: &[&str; 9], word: Ty) -> Result<()> {
    let [overview, first, small, stripes, converge, length, rest, mix, output] = *sections;
    let is_wide = word == Ty::U64;
    let mut program = Program::default();
    program.around = [("acc", word), ("seed", word), ("input", Ty::Bytes), ("inputLength", Ty::Size)]
        .map(|(name, ty)| (name.to_string(), ty))
        .into();
    let about = text.quote(
        overview,
        &[
            if is_wide {
                "The algorithm uses 64-bit addition"
            } else {
                "The algorithm uses 32-bits addition"
            },
            "Many operations require",
        ],
    )?;
    put_constants(text, overview, &about, out, &mut program)?;

    let about =
        text.quote(first, &["Each accumulator gets an initial value", "Since the seed is optional"])?;
    let own = statements(text, first, &[])?;
    out.put(&program.function(&own, "step1", &about, &["acc1", "acc2", "acc3", "acc4"], &[])?);
    let about = text.quote(
        small,
        &["When the input is too small", "Consequently, it will not", "In this case, a simplified"],
    )?;
    let own = statements(text, small, &[])?;
    let about = format!("{about} {}", text.quote(small, &["The algorithm then proceeds"])?);
    out.put(&program.function(&own, "step1Small", &about, &["acc"], &[])?);

    let about = text.quote(stripes, &["For each {lane, accumulator}"])?;
    let (own, gives) = if is_wide {
        let [round] = &functions(text, stripes)?[..] else { bail!("{stripes} has several functions") };
        (round.clone(), &[][..])
    } else {
        (statements(text, stripes, &["accN", "laneN"])?, &["accN"][..])
    };
    let about = format!(
        "{about} {}",
        text.quote(stripes, &["This shuffles the bits", "All operations are performed modulo"])?
    );
    out.put(&program.function(&own, "round", &about, gives, &[])?);

    let about = if is_wide {
        let above =
            text.quote(converge, &["All 4 lane accumulators", "The associated formula is as follows"])?;
        let about = text.quote(converge, &["Note that accumulator convergence is more complex"])?;
        let [merge] = &functions(text, converge)?[..] else { bail!("{converge} has several functions") };
        out.put(&program.function(merge, "mergeAccumulator", &about, &[], &[])?);
        text.skip(converge, INTRODUCES, &["which is then used in the convergence formula"])?;
        above
    } else {
        text.quote(converge, &["All 4 lane accumulators", "The associated formula is as follows"])?
    };
    let own = declared(statements(text, converge, &["acc1", "acc2", "acc3", "acc4"])?, word)?;
    out.put(&program.function(&own, "converge", &about, &["acc"], &[])?);

    let mut about = text.quote(
        length,
        &["The input total length is presumed known", "This step is just about adding the length"],
    )?;
    let own = statements(text, length, &[])?;
    if !is_wide {
        about = format!("{about} {}", text.quote(length, &["Note that, if input length is so large"])?);
    }
    out.put(&program.function(&own, "addLength", &about, &["acc"], &[])?);

    let about = text.quote(rest, &["There may be up to", "The final stage will digest them"])?;
    let own = statements(text, rest, &[])?;
    let before = [("input_ptr", Ty::Size, "0"), ("remainingLength", Ty::Size, "input.size")];
    let about = format!("{about} {} `input` is what remains.", text.quote(rest, &["This process ensures"])?);
    out.put(&program.function(&own, "consume", &about, &["acc"], &before)?);

    let about = text.quote(mix, &["The final mix ensures", "This is also called"])?;
    let own = statements(text, mix, &[])?;
    out.put(&program.function(&own, "avalanche", &about, &["acc"], &[])?);
    let _ = output;
    Ok(())
}

/// The statements of one block before those of a function, which uses what they declare.
fn after(before: &Block, block: &Block) -> Block {
    Block { body: before.body.iter().chain(&block.body).cloned().collect(), ..block.clone() }
}

/// §4 to §7.
fn xxh3(text: &mut Reading, out: &mut Module) -> Result<()> {
    let mut program = Program::default();
    program.around = [
        ("input", Ty::Bytes),
        ("seed", Ty::U64),
        ("secret", Ty::Bytes),
        ("inputLength", Ty::Size),
        ("acc", Ty::U64),
        ("stripesPerBlock", Ty::Size),
        ("secretLength", Ty::Size),
    ]
    .map(|(name, ty)| (name.to_string(), ty))
    .into();
    let about = text.quote("§4", &["Many operations require"])?;
    put_constants(text, "§4", &about, out, &mut program)?;
    // The default secret, which the text gives byte for byte.
    let about = text.quote("§4.1", &["The default seed is 0"])?;
    let table = code(text, "§4.1")?;
    let inside =
        table.strip_prefix("static const u8 defaultSecret[192] = {").and_then(|own| own.strip_suffix("};"));
    let shown: Vec<&str> = inside
        .context("no table of the default secret")?
        .split(',')
        .map(str::trim)
        .filter(|own| !own.is_empty())
        .collect();
    ensure!(
        shown.len() == 192
            && shown.iter().all(|own| own.len() == 4
                && own.strip_prefix("0x").is_some_and(|hex| u8::from_str_radix(hex, 16).is_ok())),
        "the default secret has {} bytes",
        shown.len()
    );
    out.define("defaultSecret", &about, "ByteArray", format!("⟨#{}⟩", list(&shown, 16)));
    program.constants.insert("defaultSecret".to_string(), Ty::Bytes);
    let mut define = |text: &mut Reading,
                      block: &Block,
                      about: &str,
                      gives: &[&str],
                      program: &mut Program|
     -> Result<()> {
        let _ = &text;
        let name = block.name.clone().context("a function without a name")?;
        out.put(&program.function(block, &name, about, gives, &[])?);
        Ok(())
    };
    let about = text.quote("§4.1", &["There is one exception though"])?;
    let [derive] = &functions(text, "§4.1")?[..] else { bail!("§4.1 has several functions") };
    let about = format!("{about} {}", text.quote("§4.1", &["The derivation treats the secrets"])?);
    define(text, derive, &about, &[], &mut program)?;
    let about = text.quote("§4.2", &["To make sure that all input bits", "These operations are denoted"])?;
    for own in functions(text, "§4.2")? {
        define(text, &own, &about, &[], &mut program)?;
    }

    // Small inputs.
    let about = text.quote("§5.1", &["The hash of empty input"])?;
    for own in functions(text, "§5.1")? {
        define(text, &own, &about, &[], &mut program)?;
    }
    for (section, first, beginnings) in [
        (
            "§5.2",
            "The algorithm starts from a single 32-bit value",
            &["Then the final output is calculated", "The secret here is read"][..],
        ),
        ("§5.3", "The algorithm starts from reading", &["Again, these values are combined"]),
        ("§5.4", "The algorithm starts from reading", &["Once again, these values"]),
    ] {
        let about = text.quote(section, &[first])?;
        let before = statements(text, section, &[])?;
        let about = format!("{about} {}", text.quote(section, beginnings)?);
        for own in functions(text, section)? {
            define(text, &after(&before, &own), &about, &[], &mut program)?;
        }
    }

    // Medium inputs, with one accumulator for XXH3-64 and two for XXH3-128.
    let about = text.quote("§6.1", &["The accumulator(s) are initialized"])?;
    let both = statements(text, "§6.1", &[])?;
    let [Statement::Comment(first), one, Statement::Comment(second), two] = &both.body[..] else {
        bail!("§6.1 has {:?}", both.body)
    };
    ensure!(
        first == "For XXH3-64" && second == "For XXH3-128",
        "the accumulators are for {first} and {second}"
    );
    for (name, own) in [("initialize_64", one), ("initialize_128", two)] {
        let block = Block {
            name: Some(name.to_string()),
            above: Vec::new(),
            parameters: Vec::new(),
            counts: Vec::new(),
            body: vec![own.clone()],
        };
        define(text, &block, &about, &["acc"], &mut program)?;
    }
    let many = |program: &mut Program, is_many: bool| {
        program.around.insert("acc".to_string(), if is_many { Ty::Words64 } else { Ty::U64 });
    };
    let about = text.quote("§6.2.1", &["This step uses a mixing operation", "This operation treat"])?;
    let [mix] = &functions(text, "§6.2.1")?[..] else { bail!("§6.2.1 has several functions") };
    define(text, mix, &about, &[], &mut program)?;
    let about = text.quote("§6.2.1", &["The mixing operation is always invoked"])?;
    let [mix] = &functions(text, "§6.2.1")?[..] else { bail!("§6.2.1 has several functions") };
    many(&mut program, true);
    define(text, mix, &about, &["acc"], &mut program)?;
    for (section, beginnings) in [
        ("§6.2.2", &["The input is read as N", "These chunks are paired up"][..]),
        ("§6.2.3", &["The input is split into", "The first 128 bytes", "Then the remaining full chunks"]),
    ] {
        let about = text.quote(section, beginnings)?;
        for own in functions(text, section)? {
            many(&mut program, own.name.as_ref().is_some_and(|name| name.contains("_128_")));
            define(text, &own, &about, &["acc"], &mut program)?;
        }
    }
    let about = text.quote("§6.3", &["The final result is extracted"])?;
    for own in functions(text, "§6.3")? {
        many(&mut program, own.name.as_ref().is_some_and(|name| name.contains("_128_")));
        define(text, &own, &about, &[], &mut program)?;
    }

    // Large inputs, with eight accumulators.
    many(&mut program, true);
    let about = text.quote("§7.1", &["The accumulators are initialized"])?;
    let own = Block { name: Some("initialize_large".to_string()), ..statements(text, "§7.1", &[])? };
    define(text, &own, &about, &["acc"], &mut program)?;
    let about = text.quote(
        "§7.2",
        &[
            "The input is consumed and processed",
            "The size of the block depends",
            "Specifically, a block consists",
            "The number of stripes per block",
        ],
    )?;
    for own in statements(text, "§7.2", &[])?.body {
        let (told, value) = match own {
            Statement::Comment(told) => (told, None),
            Statement::Assign(Expr::Name(name), value) => (String::new(), Some((name, value))),
            other => bail!("{other:?} is no size of a block"),
        };
        let Some((name, value)) = value else {
            sizes(&told)?;
            continue;
        };
        let body = vec![Statement::Declare(Some(Ty::Size), name.clone(), None, value)];
        define(
            text,
            &Block {
                name: Some(name.clone()),
                above: Vec::new(),
                parameters: Vec::new(),
                counts: Vec::new(),
                body,
            },
            &about,
            &[&name],
            &mut program,
        )?;
    }
    let about =
        text.quote("§7.2.1", &["A stripe is evenly divided", "In an accumulation step", "Each lane reads"])?;
    let [own] = &functions(text, "§7.2.1")?[..] else { bail!("§7.2.1 has several functions") };
    define(text, own, &about, &["acc"], &mut program)?;
    let about = text.quote("§7.2.1", &["The accumulation step is repeated"])?;
    let [own] = &functions(text, "§7.2.1")?[..] else { bail!("§7.2.1 has several functions") };
    define(text, own, &about, &["acc"], &mut program)?;
    let about = text.quote("§7.2.2", &["After the accumulation steps are finished"])?;
    let [own] = &functions(text, "§7.2.2")?[..] else { bail!("§7.2.2 has several functions") };
    define(text, own, &about, &["acc"], &mut program)?;
    let about = text.quote("§7.2.2", &["A round is thus"])?;
    let [own] = &functions(text, "§7.2.2")?[..] else { bail!("§7.2.2 has several functions") };
    define(text, own, &about, &["acc"], &mut program)?;
    let about = text.quote(
        "§7.3",
        &["Accumulation steps are run", "After that, run a final", "Note that the last 64 bytes"],
    )?;
    let [own] = &functions(text, "§7.3")?[..] else { bail!("§7.3 has several functions") };
    define(text, own, &about, &["acc"], &mut program)?;
    let about = text.quote("§7.4", &["In the finalization step"])?;
    let [own] = &functions(text, "§7.4")?[..] else { bail!("§7.4 has several functions") };
    define(text, own, &about, &[], &mut program)?;
    let about = text.quote("§7.4", &["XXH3-128 runs the merging procedure", "The XXH3-64 result is just"])?;
    for own in functions(text, "§7.4")? {
        define(text, &own, &about, &[], &mut program)?;
    }
    Ok(())
}

/// `default 192; at least 136`: what follows for the default secret and for the shortest one.
fn sizes(told: &str) -> Result<()> {
    let is_known = ["default 192; at least 136", "default 16; at least 9", "default 1024; at least 576"];
    ensure!(is_known.contains(&told), "a size is `{told}`");
    let [length, stripes, block] = [136, 192]
        .map(|length: u64| [length, (length - 64) / 8, 64 * ((length - 64) / 8)])
        .into_iter()
        .fold([Vec::new(), Vec::new(), Vec::new()], |mut all, own| {
            all.iter_mut().zip(own).for_each(|(all, own)| all.push(own));
            all
        });
    let said = [length, stripes, block].map(|own| format!("default {}; at least {}", own[1], own[0]));
    ensure!(said.contains(&told.to_string()), "`{told}` does not follow");
    Ok(())
}

/// What the text says and the library does not.
fn left_out(text: &mut Reading) -> Result<()> {
    text.skip_section("§Notices", "it is the notice of the text, which `spec-data/xxhash/` has whole")?;
    text.skip_section("§Version", HISTORY)?;
    text.skip_section("§Table of Contents", REFERS)?;
    for section in ["§2.1", "§3.1"] {
        text.skip(
            section,
            REASONS,
            &[
                "Each accumulator can be processed",
                "These constants are prime numbers",
                "These properties help",
            ],
        )?;
    }
    text.skip("§1", PURPOSE, &["This document describes"])?;
    text.skip("§4", REFERS, &["The three algorithms are described"])?;
    text.skip("§7.2.1", INTRODUCES, &["The accumulation step applies"])?;
    text.skip(
        "§8",
        PURPOSE,
        &[
            "The xxHash algorithms are simple",
            "They provide a system independent",
            "On 64-bit systems",
            "On 32-bit systems",
            "XXH32 becomes",
            "Finally, when vector",
        ],
    )?;
    text.skip_section("§9", REFERS)?;
    text.skip_section("§10", HISTORY)
}
