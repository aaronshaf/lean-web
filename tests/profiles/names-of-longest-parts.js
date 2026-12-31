// not yet: v8, spidermonkey, javascriptcore
// The name of a language with its script and its region is that of the longest part that has a name (UTS #35 Part 2, the algorithm for names of locales): "Traditional Chinese (Hong Kong ...)" and "Montenegrin (Latin)". `und` is
// a language with a name, "Unknown language".
const name = (locale, code) => new Intl.DisplayNames(locale, { type: 'language', fallback: 'none' }).of(code);
log(name('en', 'zh-Hant-HK'));
log(name('en', 'sr-Latn-ME'));
log(name('en', 'und-Latn'));
// Brackets inside of others are changed only where the pattern around them has some of the same kind.
log(new Intl.DisplayNames('yue', { type: 'language', languageDisplay: 'standard' }).of('sw-CD'));
/* v8, spidermonkey, javascriptcore:
"Chinese (Traditional, Hong Kong SAR China)"
"Serbian (Latin, Montenegro)"
undefined
"史瓦希里文 (剛果（金夏沙）)"
test262:
"Traditional Chinese (Hong Kong SAR China)"
"Montenegrin (Latin)"
"Unknown language (Latin)"
"史瓦希里文 (剛果［金夏沙］)"
*/
