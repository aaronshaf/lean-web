// not yet: v8, javascriptcore
// Capitals in Greek have no accents (ECMA-402 §20.1.2.1 lets an implementation have mappings for a language that `SpecialCasing.txt` does not have); here Greek has those of all languages.
log('\u03AC\u03B9'.toLocaleUpperCase('el'), '\u0390'.toLocaleUpperCase('el').length, '\u0587'.toLocaleUpperCase('hy'), 'i'.toLocaleUpperCase('tr'));
/* v8, javascriptcore:
"ΑΪ" 1 "ԵՒ" "İ"
spidermonkey, test262:
"ΆΙ" 3 "ԵՒ" "İ"
*/
