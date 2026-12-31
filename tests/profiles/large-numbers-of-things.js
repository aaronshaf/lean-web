// The plural category of a number is that of the number as it is written (ECMA-402 §17.5.1, UTS #35 Part 3, `#Operands`), also of one with more digits than a machine word has. Three things are otherwise in all engines
// (DIFFERENCES.md, "Unicode's locale data as every engine reads them"): a whole number has its last 18 digits, digits behind the point count until they are more than 10 ** 18, and both are the Number nearest to them.
const word = (locale, value) => new Intl.NumberFormat(locale, { style: 'unit', unit: 'liter', unitDisplay: 'long', maximumFractionDigits: 100 }).formatToParts(value).filter((part) => part.type === 'unit').map((part) => part.value).join();
const litres = new Intl.NumberFormat('fr', { style: 'unit', unit: 'liter', unitDisplay: 'long', useGrouping: false });
for (const n of [1e17, 1e18, 2e18, 1e21]) log(litres.format(n).replace(/[\u00A0\u202F]/g, ' '), new Intl.PluralRules('fr').select(n), new Intl.PluralRules('en').select(n));
// French has one word for 0 and 1. By all of their digits none of these is 0 or 1.
log(...[10n ** 18n + 1n, 10n ** 18n + 2n, 7n * 10n ** 18n + 1n, 7n * 10n ** 18n + 5n].map((n) => word('fr', n)));
// Russian looks at the last two digits: 71 would be like 1, and the Number nearest to it ends in 64, which is like 4.
log(word('ru', 1n), word('ru', 4n), word('ru', 5n), word('ru', 123456789012345671n));
// Filipino has another word where the digits behind the point end in 4, 6 or 9. All digits of the second and the third say the opposite of what the first 19 say as a Number.
log(...['0.4', '0.1234567890123464708100733', '0.1234567890123472627101466'].map((text) => word('fil', text)));
/* all:
"100000000000000000 litres" "many" "other"
"1000000000000000000 litre" "one" "other"
"2000000000000000000 litre" "one" "other"
"1000000000000000000000 litre" "one" "other"
"litre" "litres" "litre" "litres"
"литр" "литра" "литров" "литра"
"na litro" "na litro" "litro"
*/
