//! What `docs/` and `DIFFERENCES.md` have about the texts of the network protocols (`rfc_text::documents`).

use rfc_text::documents::{Documents, rfc};

use crate::DATA;

pub const DOCUMENTS: Documents = Documents { data: DATA, section: "Network protocols", named: rfc };

#[cfg(test)]
mod tests {
    use std::path::Path;

    use rfc_text::documents::Quoted;

    use super::*;

    /// spec 069 FR1, spec 002 FR1, spec 010 FR7: every correction has its page, its line in the list of the pages and its entry in
    /// `DIFFERENCES.md`, and no entry there is about another page.
    #[test]
    fn corrections_of_network_protocols_have_a_page_and_an_entry() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        assert_eq!(DOCUMENTS.missing(&root).unwrap(), Vec::<String>::new());
        let quoted = DOCUMENTS.quoted(&root).unwrap();
        // Those about RFC 5246, RFC 6066 and RFC 9147 are about no correction.
        for text in ["rfc5246", "rfc6066", "rfc6347", "rfc9147"] {
            let is_page = |one: &&Quoted| one.text == text && one.at.starts_with("docs/spec-issues/");
            assert!(quoted.iter().find(is_page).is_some_and(|one| !one.quotations.is_empty()), "{text}");
        }
        assert_eq!(DOCUMENTS.corrections(&root).unwrap().len(), 1);
    }
}
