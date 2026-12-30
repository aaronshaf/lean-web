//! The sections that are read whole. What is generated only names the section of its text, `see RFC 9846, 4.2.3`, so that this is open until
//! somebody writes all that it says. These here somebody has read: they say nothing but how something is written, and that is all here. So
//! they are cited, `RFC 9846, B.3.1`, and count as done.

/// Each text with its sections.
const WHOLE: [(&str, &str); 25] = [
    ("rfc9846", "3.4 3.5 3.8 B.1 B.2 B.3 B.3.1 B.3.1.1 B.3.1.2 B.3.1.3 B.3.2 B.3.3 B.3.4 B.3.5"),
    ("rfc8879", "7.2"),
    ("rfc9345", "4.1"),
    ("rfc8734", "4"),
    ("rfc10024", "7.1 7.2 7.3 7.4"),
    ("tls-mlkem", "4.1"),
    ("tls-mldsa", "3 5"),
    ("rfc8998", "1 2"),
    ("tls-trust-anchor-ids", "7.2"),
    ("rfc5246", "4.6.1 4.8 A.2 A.3 A.4 A.4.1 A.4.2 A.4.3 A.4.4 A.6"),
    ("rfc5077", "7"),
    ("rfc5288", "5"),
    ("rfc5289", "5"),
    ("rfc7905", "3"),
    ("rfc8422", "5.1.1 9"),
    ("rfc4279", "6"),
    ("rfc5489", "6"),
    ("rfc6066", "2"),
    ("rfc5746", "6"),
    ("rfc8449", "7"),
    ("rfc9147", "5.4 A.2 A.3 A.4"),
    ("rfc6347", "4.3.1 4.3.2"),
    ("rfc9849", "11.2"),
    ("rfc6962", "6"),
    ("rfc9162", "4.5 4.6 4.11 4.12 6.3"),
];

/// The sections, each with its text.
pub fn all() -> impl Iterator<Item = (&'static str, &'static str)> {
    WHOLE.iter().flat_map(|(text, sections)| sections.split(' ').map(move |section| (*text, section)))
}

pub fn has(text: &str, section: &str) -> bool {
    all().any(|own| own == (text, section))
}
