//! Whether an answer is what the vectors say.

use conformance::Verdict;
use serde_json::{Value, json};

/// What is expected where an algorithm gives no result.
pub fn no_result() -> Value {
    json!({ "error": true })
}

/// What is expected where the vectors have a wrong result: there is one, and it is another.
pub fn another(wrong: Value) -> Value {
    json!({ "other than": wrong })
}

/// An answer is right when it has every value that is expected, and an error exactly when one is expected. What is wrong
/// says no values, so that cases that go wrong in the same way are counted together.
pub fn judge(expected: &Value, answer: &Value) -> Verdict {
    if *expected == no_result() {
        return match answer.get("error") {
            Some(_) => Verdict::pass(),
            None => Verdict::fail("it gives a result, and there is none"),
        };
    }
    if let Some(why) = answer.get("error") {
        return Verdict::fail(format!("it gives no result: {}", why.as_str().unwrap_or_default()));
    }
    let (wanted, is_wrong) = match expected.get("other than") {
        Some(wrong) => (wrong, true),
        None => (expected, false),
    };
    let Some(wanted) = wanted.as_object().filter(|wanted| !wanted.is_empty()) else {
        return Verdict::fail("nothing is expected");
    };
    if let Some(name) = wanted.keys().find(|name| answer.get(name.as_str()).is_none()) {
        return Verdict::fail(format!("no `{name}`"));
    }
    let different = wanted.iter().find(|(name, value)| answer.get(name.as_str()) != Some(value));
    match (different, is_wrong) {
        (None, false) | (Some(_), true) => Verdict::pass(),
        (Some((name, _)), false) => Verdict::fail(format!("another `{name}`")),
        (None, true) => Verdict::fail("it gives the result that is wrong"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR6, FR15: an answer passes only when every value is the right one, and nothing passes for a result where
    /// there is none, or for an error where there is a result.
    #[test]
    fn only_the_right_answer_passes() {
        let (text, tag) = (json!({ "text": "00" }), json!({ "text": "00", "tag": "11" }));
        assert_eq!(judge(&text, &tag), Verdict::pass());
        assert_eq!(judge(&tag, &text), Verdict::fail("no `tag`"));
        assert_eq!(judge(&text, &json!({ "text": "01" })), Verdict::fail("another `text`"));
        assert_eq!(judge(&text, &json!({ "error": "FAIL" })), Verdict::fail("it gives no result: FAIL"));
        assert_eq!(judge(&no_result(), &json!({ "error": "FAIL" })), Verdict::pass());
        assert_eq!(judge(&no_result(), &text), Verdict::fail("it gives a result, and there is none"));
        assert_eq!(judge(&json!({}), &text), Verdict::fail("nothing is expected"));
    }

    /// spec 063 FR6: where the vectors have a wrong result, the wrong one, no result and an answer without it fail.
    #[test]
    fn a_wrong_result_is_told_from_the_right_one() {
        let wrong = another(json!({ "key": "00" }));
        assert_eq!(judge(&wrong, &json!({ "key": "01" })), Verdict::pass());
        assert_eq!(
            judge(&wrong, &json!({ "key": "00" })),
            Verdict::fail("it gives the result that is wrong")
        );
        assert_eq!(judge(&wrong, &json!({ "text": "01" })), Verdict::fail("no `key`"));
        assert_eq!(judge(&wrong, &json!({ "error": "FAIL" })), Verdict::fail("it gives no result: FAIL"));
        assert_eq!(judge(&another(json!({})), &json!({ "key": "01" })), Verdict::fail("nothing is expected"));
    }
}
