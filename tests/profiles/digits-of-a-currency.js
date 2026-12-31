// not yet: spidermonkey, javascriptcore
// How many digits an amount has behind its point (ECMA-402 §16.5.1, CurrencyDigits). The text leaves open how many where there is information about a currency; here it is what Unicode's locale data say, 0 for HUF, IQD, LUF and ITL,
// as in V8. SpiderMonkey and JavaScriptCore go by ISO 4217, by its lists of currencies in use and of old ones. All have 2 for a currency that nobody knows.
const digits = (currency) => new Intl.NumberFormat('en', { style: 'currency', currency }).resolvedOptions().maximumFractionDigits;
log(...['EUR', 'JPY', 'KWD', 'CLF', 'HUF', 'IQD', 'LUF', 'ITL', 'XXX', 'AAA'].map((code) => `${code}:${digits(code)}`));
/* v8, test262:
"EUR:2" "JPY:0" "KWD:3" "CLF:4" "HUF:0" "IQD:0" "LUF:0" "ITL:0" "XXX:2" "AAA:2"
spidermonkey, javascriptcore:
"EUR:2" "JPY:0" "KWD:3" "CLF:4" "HUF:2" "IQD:3" "LUF:2" "ITL:2" "XXX:2" "AAA:2"
*/
