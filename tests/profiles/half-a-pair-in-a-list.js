// A list can have half of a surrogate pair in it, which is a letter of no language: "y" is "e" in Spanish before an i with one behind it, and not before one alone, and Hebrew has its hyphen before it (ECMA-402 §14.5.2, UTS #35 Part 2,
// `#ListPatterns`).
const lists = [['a', 'i\uD800'], ['a', '\uD800'], ['a', '\uD800', 'b'], ['a', 'b', 'i\uDC00'], ['\uD800', 'i']];
for (const locale of ['es', 'he', 'en']) log(locale, ...lists.map((list) => new Intl.ListFormat(locale).format(list)));
log(...new Intl.ListFormat('en').formatToParts(['a', '\uD800', 'b']).map((part) => `${part.type}:${part.value}`));
/* all:
"es" "a e i\ud800" "a y \ud800" "a, \ud800 y b" "a, b e i\udc00" "\ud800 e i"
"he" "a ו-i\ud800" "a ו-\ud800" "a, \ud800 ו-b" "a, b ו-i\udc00" "\ud800 ו-i"
"en" "a and i\ud800" "a and \ud800" "a, \ud800, and b" "a, b, and i\udc00" "\ud800 and i"
"element:a" "literal:, " "element:\ud800" "literal:, and " "element:b"
*/
