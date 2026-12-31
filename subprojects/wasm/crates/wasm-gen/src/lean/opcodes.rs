//! The instructions of the binary format in the form in which the decoder reads them: a row for each production of `Binstr`, by its first
//! byte and, behind 0xFB, 0xFC and 0xFD, by the number that follows it.
//!
//! A row names the readers of the operands, and the constructor of the production says that what they read is the instruction
//! (`Wasm.Binary.Operands`). That no production is missing is a theorem, by cases. Blocks have instructions in them; their bytes are named, and
//! they are read by hand (`Wasm.Binary.Instructions`).

use std::fmt::Write as _;

use anyhow::{Context, Result, bail, ensure};

use super::con::{Con, Item};

/// The bytes that a number follows.
const PREFIXES: &[&str] = &["0xFB", "0xFC", "0xFD", "0xFE"];

/// The two instructions whose operand has 16 bytes, and the one with a byte that is always 0, with the names of their rows and of the
/// theorems that they are the productions.
const LONG: &[(&str, &str)] =
    &[("VCONST_V128", "vconst"), ("VSHUFFLE_X_I8_16", "vshuffle"), ("ATOMIC_FENCE", "fence")];

/// The conditions of an instruction that name what is read. They have to be unfolded to see that they hold for every value.
const OF_OPERANDS: &str = "Instr.";

/// A production, as far as its row needs it.
struct Opcode<'a> {
    name: &'a str,
    first: &'a str,
    number: Option<&'a str>,
    /// The readers of the operands.
    operands: Vec<String>,
    /// The propositions that the constructor takes proofs of.
    proofs: Vec<&'a str>,
    /// How many premises there are in all.
    premises: usize,
    /// Whether the index of a lane stands there, which the source reads as the index of a label first.
    has_lane: bool,
    has_instructions: bool,
}

impl<'a> Opcode<'a> {
    fn of(con: &'a Con) -> Result<Opcode<'a>> {
        let first = con.conclusion.split('[').nth(1).and_then(|rest| rest.get(..4));
        let first = first.filter(|first| first.starts_with("0x")).context("no first byte")?;
        let mut out = Opcode {
            name: &con.name,
            first,
            number: None,
            operands: vec![],
            proofs: vec![],
            premises: 0,
            has_lane: false,
            has_instructions: false,
        };
        for item in &con.items {
            let premise = match item {
                Item::Binder(..) => continue,
                Item::Proof(_, prop) => {
                    out.proofs.push(prop);
                    continue;
                }
                Item::Premise(premise) => premise.as_str(),
            };
            out.premises += 1;
            let number = premise.split_once("(BitVec.ofNat 32 ").and_then(|(_, rest)| rest.split_once(')'));
            if let Some((number, _)) = number.filter(|_| premise.starts_with("Spec.Bu32 ")) {
                ensure!(out.number.replace(number).is_none(), "two numbers");
            } else if let Some(rest) = premise.strip_prefix("Spec.Blist Spec.") {
                out.operands.push(format!("(Blist {})", rest.split(' ').next().unwrap_or_default()));
            } else if let Some(rest) = premise.strip_prefix("Spec.B") {
                out.operands.push(format!("B{}", rest.split(' ').next().unwrap_or_default()));
            } else if premise == "uN.mk? 8 l.toNat = some c" {
                out.has_lane = true;
            } else if premise.contains("→ Spec.Binstr ") {
                out.has_instructions = true;
            } else if premise.contains("→ Spec.Btagidx ") {
                // The clauses of a legacy `try` are read with its instructions.
            } else if !LONG.iter().any(|(name, _)| *name == out.name) && !premise.contains(".length = ") {
                bail!("a premise that no row has: {premise}");
            }
        }
        ensure!(out.number.is_some() == PREFIXES.contains(&first), "a number behind {first}");
        Ok(out)
    }

    /// The names of what is known of the operands.
    fn known(&self) -> Vec<String> {
        (1..=self.operands.len()).map(|i| format!("g_{i}")).collect()
    }

    /// The constructor with the proofs that it takes.
    fn constructor(&self) -> String {
        let proof = |prop: &&str| match prop.split(' ').next().filter(|name| name.starts_with(OF_OPERANDS)) {
            Some(name) => format!(" (by unfold {name}; decide +kernel)"),
            None => " (by decide +kernel)".to_string(),
        };
        format!(".{}{}", self.name, self.proofs.iter().map(proof).collect::<String>())
    }

    fn row(&self) -> Result<String> {
        if let Some((_, row)) = LONG.iter().find(|(name, _)| *name == self.name) {
            return Ok(row.to_string());
        }
        let known = self.known();
        let all: String = known.iter().map(|g| format!(" {g}")).collect();
        let readers: String = self.operands.iter().map(|reader| format!(" {reader}")).collect();
        let constructor = self.constructor();
        Ok(match (self.number, known.len()) {
            (None, 0) => format!(".byte {} _ ({constructor})", self.first),
            (None, n @ (1 | 2)) => {
                format!(".{} {}{readers} fun{all} => {constructor}{all}", ["one", "two"][n - 1], self.first)
            }
            (Some(k), n @ 0..=2) => {
                let lane = if self.has_lane { " (lane_is _)" } else { "" };
                format!(
                    ".{} {k}{readers} fun g_0{all} => {constructor} g_0{lane}{all}",
                    ["alone", "one", "two"][n]
                )
            }
            // The first operand says of both types whether they have null.
            (Some(k), 4) if self.operands[0] == "Bcastop" => {
                let name = self.name.trim_end_matches("_REF_REF");
                let value = format!("(f := fun t l ht_1 ht_2 => .{name} l (.REF t.1 ht_1) (.REF t.2 ht_2))");
                format!(
                    ".four {value} {k}{readers} fun g_0 (g_1 : Spec.Bcastop _ (_, _)) g_2 g_3 g_4 => {constructor} g_0{all}"
                )
            }
            (_, n) => bail!("{n} operands"),
        })
    }

    /// The case of the production in the proof that no row is missing.
    fn case(&self) -> String {
        let known = self.known();
        let all: String = known.iter().map(|g| format!(" {g}")).collect();
        let holes = " _".repeat(self.proofs.len());
        if let Some((_, row)) = LONG.iter().find(|(name, _)| *name == self.name) {
            let all: String = (1..self.premises).map(|i| format!(" g_{i}")).collect();
            return format!("  | {}{holes} g_0{all} => exact {row}_complete rfl g_0{all}", self.name);
        }
        let derived = match known.len() {
            0 => "⟨rfl, rfl⟩".to_string(),
            n => format!(
                "⟨{}rfl, {}⟩",
                "_, ".repeat(if n == 1 { 0 } else { 2 * n }),
                known.join(", ") + ", rfl"
            ),
        };
        let derived = if known.len() == 1 { "⟨_, g_1, rfl⟩".to_string() } else { derived };
        if self.number.is_none() {
            return format!("  | {}{holes}{all} => exact ⟨_, rfl, {derived}⟩", self.name);
        }
        // The bytes of the number, and those behind it.
        let parts = match known.len() {
            0 => "(List.append_nil _).symm",
            1 => "rfl",
            2 => "(List.append_assoc ..)",
            _ => "(by simp)",
        };
        let lane = if self.has_lane { " _" } else { "" };
        format!(
            "  | {}{holes} g_0{lane}{all} => exact Numbered.Complete.intro {parts} g_0 rfl {derived}",
            self.name
        )
    }
}

/// The module with the rows of these productions, which are all of `Binstr`.
pub fn module(cons: &[Con]) -> Result<String> {
    let all = cons.iter().map(|con| Opcode::of(con).with_context(|| con.name.clone()));
    let all = all.collect::<Result<Vec<Opcode>>>()?;
    let mut out = String::from(
        "import Wasm.Binary.Operands\n\n/-!\nThe instructions of the binary format, by their first byte and by the number behind it: how their operands are read, and that none is missing.\nGenerated from the productions of `Binstr` in the WebAssembly specification. Do not edit.\n-/\n\nset_option maxRecDepth 4000\n\nnamespace Wasm.Binary\n\n",
    );
    let rows = |all: &[&Opcode]| -> Result<String> {
        let rows = all.iter().map(|op| op.row().with_context(|| op.name.to_string()));
        Ok(rows
            .collect::<Result<Vec<_>>>()?
            .iter()
            .map(|row| format!("  {row}"))
            .collect::<Vec<_>>()
            .join(",\n"))
    };
    let cases = |all: &[&Opcode]| all.iter().map(|op| op.case()).collect::<Vec<_>>().join("\n");
    for prefix in PREFIXES {
        let own: Vec<&Opcode> = all.iter().filter(|op| op.first == *prefix).collect();
        let name = &prefix[2..];
        writeln!(
            out,
            "/-- The instructions behind {prefix}, by the number that follows it. -/\ndef rows_{name} : List (Numbered {prefix}) := [\n{}]\n\n/-- spec 016 FR2: none is missing. -/\ntheorem complete_{name} : Numbered.Complete rows_{name} := by\n  intro bs v g\n  cases g with\n{}\n",
            rows(&own)?,
            cases(&own)
        )?;
    }
    let (blocks, plain): (Vec<&Opcode>, Vec<&Opcode>) =
        all.iter().filter(|op| op.number.is_none()).partition(|op| op.has_instructions);
    let mut bytes: Vec<&str> = blocks.iter().map(|op| op.first).collect();
    bytes.dedup();
    let behind =
        PREFIXES.iter().map(|p| format!(",\n  .numbered rows_{0} complete_{0}", &p[2..])).collect::<String>();
    writeln!(
        out,
        "/-- The bytes that a block begins with. -/\ndef isBlock (b : Byte) : Bool := {}\n\n/-- The other instructions, by their first byte. -/\ndef opcodes : List Opcode := [\n{}{behind}]\n",
        bytes.iter().map(|b| format!("b == {b}")).collect::<Vec<_>>().join(" || "),
        rows(&plain)?
    )?;
    let names = |i: usize| format!("h_{}", i + 1);
    let first: String = PREFIXES
        .iter()
        .enumerate()
        .map(|(i, p)| format!("  by_cases {0} : b = {p}\n  · subst {0}; exact ⟨_, rfl, g⟩\n", names(i)))
        .collect();
    let case = |op: &Opcode| match PREFIXES.iter().position(|p| *p == op.first) {
        Some(i) => format!("  | {} => exact absurd rfl {}", op.name, names(i)),
        None if op.has_instructions => format!("  | {} => cases h", op.name),
        None => op.case(),
    };
    writeln!(
        out,
        "/-- spec 016 FR2: none is missing but for blocks. -/\ntheorem complete_opcodes {{b : Byte}} {{bs : List Byte}} {{v : Instr}} (g : Spec.Binstr (b :: bs) v) (h : isBlock b = false) :\n    ∃ row, opcodes.find? (·.first == b) = some row ∧ row.rest.derives bs v := by\n{first}  cases g with\n{}\n\nend Wasm.Binary",
        all.iter().map(case).collect::<Vec<_>>().join("\n")
    )?;
    Ok(out)
}
