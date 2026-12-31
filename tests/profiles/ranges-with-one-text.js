// What both numbers of a range have is written once, also the word for a power of ten, and a small number has none: so two ranges can have one text, which ECMA-402 forbids (§16.5.21, `docs/spec-issues/intl-ambiguous-ranges.md`).
// One letter is not left out.
const ranges = (locale, options, pairs) => { const format = new Intl.NumberFormat(locale, options); log(...pairs.map(([a, b]) => format.formatRange(a, b))); };
ranges('en', { notation: 'compact', compactDisplay: 'long' }, [[1, 2000], [1000, 2000], [2, 1000], [2000, 1000]]);
ranges('de', { notation: 'compact' }, [[1, 2000000], [1000000, 2000000]]);
ranges('en', { notation: 'compact' }, [[1, 2000], [1000, 2000]]);
/* all:
"1–2 thousand" "1–2 thousand" "2–1 thousand" "2–1 thousand"
"1–2 Mio." "1–2 Mio."
"1–2K" "1K – 2K"
*/
