// not yet: v8, spidermonkey, javascriptcore
// Which pieces of a text are words, and where a word ends (ECMA-402 §19.7.1 and §19.8.1 leave them to the implementation). A colon is inside of a word in Swedish, and in other languages by the default rules of UAX #29, but not by those
// that CLDR has had for years. An underscore joins letters and is none itself, and so is the sign that repeats an ideograph.
const pieces = (text, locale = 'en') => [...new Intl.Segmenter(locale, { granularity: 'word' }).segment(text)].map((s) => (s.isWordLike ? `<${s.segment}>` : s.segment)).join(' ');
log(pieces('a_b'), pieces('_'), pieces('a:b'), pieces('a:b', 'sv'), pieces('1:2'));
log(pieces('\u3005'), pieces('\u3006'), pieces('\u3042'), pieces('\u00BD'), pieces('\u{1F600}'));
// A cedilla by itself is among the letters that words are found by, and a mark with a space in front of it is none. Marks of scripts without spaces and radicals of Han are words for SpiderMonkey.
log(pieces('\u00B8'), pieces(' \u0345'), pieces('\u0E34'), pieces('\u2E80'));
/* v8, javascriptcore:
"<a_b>" "_" "<a:b>" "<a:b>" "<1> : <2>"
"々" "<〆>" "<あ>" "½" "😀"
"<¸>" " ͅ" "ิ" "⺀"
spidermonkey:
"<a_b>" "<_>" "<a> : <b>" "<a:b>" "<1> : <2>"
"<々>" "〆" "<あ>" "½" "😀"
"<¸>" " ͅ" "<ิ>" "<⺀>"
test262:
"<a_b>" "_" "<a:b>" "<a:b>" "<1> : <2>"
"<々>" "<〆>" "<あ>" "½" "😀"
"<¸>" " ͅ" "ิ" "⺀"
*/
