//! The formulas of the text (PNG 3, §11.3.2.6, §12.1, §12.4, §13.6, §13.12, §13.13, §13.16 and annex C) as functions of rational numbers. A power
//! whose exponent is no number of bits needs one more function, for it is not rational.

use anyhow::{Context as _, Result, ensure};
use rfc_text::reading::Reading;
use units::sentences::Form;

use super::table;
use crate::formula::{Equation, Scope, Term};
use crate::lean::{self, Module};

/// The numbers of bits, and the functions that the text names and does not define.
const SCOPE: Scope<'_> = Scope {
    naturals: &["sampledepth", "desired_sampledepth"],
    functions: &["TransferFunction", "inverse_display_transfer"],
};

/// The formulas of a paragraph: the name that each begins with, what it is called in Lean, and what it is.
struct Formulas {
    section: &'static str,
    names: &'static [(&'static str, &'static str, &'static str)],
}

/// Those in the order of the text, by the parts of the module.
const FORMULAS: &[(&str, &[Formulas])] = &[
    (
        "A transfer function for a narrow range (§11.3.2.6)",
        &[Formulas {
            section: "§11.3.2.6",
            names: &[("out", "cICP.extended", "How a transfer function goes on below 0")],
        }],
    ),
    (
        "What an encoder writes (§12.1)",
        &[
            Formulas {
                section: "§12.1",
                names: &[(
                    "integer_sample",
                    "Encoder.sample",
                    "The sample for an intensity from 0 to 1, a floating-point value",
                )],
            },
            Formulas {
                section: "§12.1",
                names: &[(
                    "gamma",
                    "Encoder.gammaOfScene",
                    "The gamma value where the intensities are those of the scene",
                )],
            },
            Formulas {
                section: "§12.1",
                names: &[(
                    "gamma",
                    "Encoder.gammaOfOutput",
                    "The gamma value where the end-to-end exponent is 1",
                )],
            },
            Formulas {
                section: "§12.1",
                names: &[(
                    "gamma",
                    "Encoder.gammaOfDisplay",
                    "The gamma value of an image that a display shows well",
                )],
            },
        ],
    ),
    (
        "Sample depths (§12.4 and §13.12)",
        &[
            Formulas {
                section: "§12.4",
                names: &[("output", "scaled", "A sample at another depth, by the linear equation")],
            },
            Formulas { section: "§13.12", names: &[("output", "Viewer.scaled", "The same for a viewer")] },
            Formulas {
                section: "§13.12",
                names: &[
                    ("MAXINSAMPLE", "mostIn", "The largest sample of the image"),
                    ("MAXOUTSAMPLE", "mostOut", "The largest sample at the depth that a viewer wants"),
                ],
            },
        ],
    ),
    (
        "Pixels that are not square (§13.6)",
        &[Formulas {
            section: "§13.6",
            names: &[
                ("image_ratio", "Viewer.imageRatio", "How tall a pixel of the image is by its width"),
                ("display_ratio", "Viewer.displayRatio", "The same for a pixel of the display"),
                ("scale_factor_X", "Viewer.scaleX", "How much a viewer expands an image horizontally"),
                ("scale_factor_Y", "Viewer.scaleY", "How much a viewer expands an image vertically"),
            ],
        }],
    ),
    (
        "What a viewer shows (§13.13)",
        &[
            Formulas {
                section: "§13.13",
                names: &[
                    ("sample", "Viewer.sample", "A sample as a number from 0 to 1"),
                    ("display_output", "Viewer.displayOutput", "The intensity that is wanted of the display"),
                    ("display_input", "Viewer.displayInput", "What the display gets for it"),
                    (
                        "framebuf_sample",
                        "Viewer.frameBufferSample",
                        "The same as a sample of the frame buffer",
                    ),
                ],
            },
            Formulas {
                section: "§13.13",
                names: &[(
                    "display_input",
                    "Viewer.displayInputOfPower",
                    "The input of a display whose transfer function is a power",
                )],
            },
            Formulas {
                section: "§13.13",
                names: &[
                    ("gamma", "Viewer.gammaForUser", "The gamma value when the user has a wish"),
                    (
                        "decoding_exponent",
                        "Viewer.decodingExponent",
                        "The exponent that a viewer decodes with",
                    ),
                ],
            },
        ],
    ),
    (
        "An image on a background (§13.16)",
        &[Formulas {
            section: "§13.16",
            names: &[(
                "output",
                "composited",
                "A sample of an image on a background, as intensities from 0 to 1",
            )],
        }],
    ),
    (
        "The exponents between an image sensor and a display (annex C, which is informative)",
        &[Formulas {
            section: "§C",
            names: &[(
                "intensity",
                "crtIntensity",
                "The light of a cathode ray tube for the voltage of its electron gun",
            )],
        }],
    ),
];

/// Defines one, with the words of the text beside it.
fn define(out: &mut Module, section: &str, name: &str, about: &str, equation: &Equation) -> Result<()> {
    for (i, term) in equation.terms.iter().enumerate() {
        // `x = a = b` says that a and b are the same.
        let name = if i == 0 { name.to_string() } else { format!("{name}'") };
        let written = if i == 0 { equation.written[0].clone() } else { equation.written.join(" = ") };
        let about = format!("{about}: \"{} = {written}\" ({section}).", equation.name);
        let (given, of, term) = SCOPE.lean(term)?;
        out.define(&format!("{name}{given}"), &about, &of, &term);
    }
    Ok(())
}

/// The module with all of them.
pub fn module(png: &mut Reading) -> Result<Module> {
    let about = "The formulas of the text, on rational numbers (PNG 3 §11.3.2.6, §12, §13 and annex C). `pow` is a power whose exponent is any \
                 number, which is not rational: it is for who uses the formula to say how close it has to be.";
    let mut out = Module::new("Png.Formulas", "PNG 3", about, &[]);
    for (part, paragraphs) in FORMULAS {
        out.part(part);
        for Formulas { section, names } in *paragraphs {
            let paragraph = png.next(section, Form::Code)?;
            // `   = b` goes on with the line before it.
            let mut lines: Vec<String> = Vec::new();
            for line in &paragraph.lines {
                match (line.trim_start().starts_with("= "), lines.last_mut()) {
                    (true, Some(last)) => *last += &format!(" {}", line.trim()),
                    _ => lines.push(line.trim().to_string()),
                }
            }
            ensure!(
                lines.len() == names.len(),
                "{section} has {} formulas, and not {}",
                lines.len(),
                names.len()
            );
            for (line, (own, name, about)) in lines.iter().zip(*names) {
                let equation = Equation::read(line).with_context(|| section.to_string())?;
                ensure!(
                    equation.name == *own,
                    "{section} has a formula for {} and not for {own}",
                    equation.name
                );
                define(&mut out, section, name, about, &equation)?;
            }
        }
    }
    exponents(png, &mut out)?;
    Ok(out)
}

/// The two tables of annex C: what each exponent is, and the formulas for two of them.
fn exponents(png: &mut Reading, out: &mut Module) -> Result<()> {
    // Each exponent with what the text says it is, and its formula if there is one.
    let mut found: Vec<(String, String, Option<Equation>)> = Vec::new();
    for _ in 0..2 {
        let table = table(png, "§C", None)?;
        for row in table.rows()? {
            let [name, says] = row[..] else { anyhow::bail!("{row:?} is no exponent") };
            // A formula stands in a line of its own below the words.
            let (says, formula) =
                says.split_once('\n').map_or((says, None), |(says, formula)| (says, Some(formula)));
            let formula = formula.map(Equation::read).transpose()?;
            ensure!(
                formula.as_ref().is_none_or(|own| own.name == name),
                "{name} has the formula of another one"
            );
            found.push((name.to_string(), says.trim_end_matches('.').to_string(), formula));
        }
    }
    let says = found.iter().filter(|(.., formula)| formula.is_none());
    let says = says.map(|(name, says, _)| lean::wrapped(&format!("- `{name}` is \"{says}\" (§C)."), 2));
    out.put(&format!("/-!\n{}\n-/", says.collect::<Vec<_>>().join("\n")));
    for (name, says, formula) in &found {
        let Some(formula) = formula else { continue };
        let names = formula.terms.iter().flat_map(Term::names);
        for given in names {
            ensure!(
                found.iter().any(|(own, ..)| own == given),
                "the formula of {name} has a name that nobody knows"
            );
        }
        define(out, "§C", name, &format!("{name}, \"{says}\""), formula)?;
    }
    Ok(())
}
