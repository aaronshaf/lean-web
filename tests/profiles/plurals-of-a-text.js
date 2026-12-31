// not yet: v8
// A String is a number with all its digits for `select`, and a BigInt is one, too (ECMA-402 §17.3.3), as they are for `format`. In English a number with digits behind its point is no "one".
const rules = new Intl.PluralRules('en', { maximumFractionDigits: 100 });
const kind = (value) => { try { return rules.select(value); } catch (error) { return error.name; } };
log(kind('1'), kind('1.5'), kind('1.00000000000000000001'), kind(1n), kind(2n));
const miles = new Intl.NumberFormat('en', { style: 'unit', unit: 'mile', unitDisplay: 'long', maximumFractionDigits: 100 });
log(miles.format('1'), miles.format('1.00000000000000000001'), miles.format(1n));
/* v8:
"one" "other" "one" "TypeError" "TypeError"
"1 mile" "1.00000000000000000001 miles" "1 mile"
spidermonkey, javascriptcore, test262:
"one" "other" "other" "one" "other"
"1 mile" "1.00000000000000000001 miles" "1 mile"
*/
