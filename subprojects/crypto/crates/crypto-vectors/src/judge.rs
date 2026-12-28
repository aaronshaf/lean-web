//! Whether an answer is what the vectors say.

use conformance::Verdict;
use serde_json::{Value, json};

/// What is expected where an algorithm gives no result.
pub fn no_result() -> Value {
    json!({ "error": true })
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
    let Some(expected) = expected.as_object().filter(|expected| !expected.is_empty()) else {
        return Verdict::fail("nothing is expected");
    };
    match expected.iter().find(|(name, value)| answer.get(name.as_str()) != Some(value)) {
        Some((name, _)) => Verdict::fail(format!("another `{name}`")),
        None => Verdict::pass(),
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
        assert_eq!(judge(&tag, &text), Verdict::fail("another `tag`"));
        assert_eq!(judge(&text, &json!({ "text": "01" })), Verdict::fail("another `text`"));
        assert_eq!(judge(&text, &json!({ "error": "FAIL" })), Verdict::fail("it gives no result: FAIL"));
        assert_eq!(judge(&no_result(), &json!({ "error": "FAIL" })), Verdict::pass());
        assert_eq!(judge(&no_result(), &text), Verdict::fail("it gives a result, and there is none"));
        assert_eq!(judge(&json!({}), &text), Verdict::fail("nothing is expected"));
    }
}
