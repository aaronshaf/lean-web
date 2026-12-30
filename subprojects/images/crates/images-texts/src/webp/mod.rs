//! RFC 9649, for what it says formally: the drawings of its chunks, and its tables and lists (spec 066 FR4, FR18). Its sentences and its code have marks (`cargo xtask coverage --show rfc9649`).

mod chunks;
mod lossless;

use anyhow::Result;
use rfc_text::reading::Reading;

use crate::lean::Module;

/// The Lean files, by their names in the directory.
pub fn files(rfc: &mut Reading) -> Result<Vec<(String, String)>> {
    let modules = [chunks::module(rfc)?, lossless::module(rfc)?];
    // Everything else has a mark for its Lean, and a second reader.
    rfc.ask_for_no_more();
    Ok(modules.map(Module::file).to_vec())
}
