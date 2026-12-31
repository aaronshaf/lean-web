// not yet: javascriptcore
// What parts the groups of a number in the French of Switzerland: the sign that the locale data have for it.
log(...['fr-CH', 'de-CH', 'it-CH'].map((locale) => new Intl.NumberFormat(locale).format(1234567).replace(/\u202F/g, '~').replace(/\u00A0/g, '_')));
/* v8, spidermonkey, test262:
"1'234'567" "1'234'567" "1'234'567"
javascriptcore:
"1~234~567" "1'234'567" "1'234'567"
*/
