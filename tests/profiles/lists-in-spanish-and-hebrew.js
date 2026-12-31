// not yet: v8, spidermonkey, javascriptcore
// The last two elements of a list in Spanish and Hebrew (UTS #35 Part 2, List Patterns). Before a number that begins with eleven "o" is "u" in Spanish, also with groups behind it. In Hebrew a hyphen stands before what does
// not begin with a Hebrew letter, and a mark of punctuation of that script is none. The profile of test262 has no `Intl`.
const spanish = new Intl.ListFormat('es', { type: 'disjunction' });
log(spanish.format(['10', '11']), spanish.format(['10', '11.000']), spanish.format(['10', '110']));
// A letter, a ligature of two letters, a digit, and the mark U+05F3.
const hebrew = new Intl.ListFormat('he');
log(['\u05D0', '\u05F2', '8', '\u05F3'].map((last) => hebrew.format(['a', last]).includes('-')).join());
/* v8, spidermonkey, javascriptcore:
"10 u 11" "10 o 11.000" "10 o 110"
"false,false,true,false"
test262:
throws ReferenceError
*/
