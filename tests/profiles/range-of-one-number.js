// Whether both ends of a range are one number is asked of the numbers, and its plural category is that of the pair (ECMA-402 §16.5.19 and §17.5.4, `docs/spec-issues/intl-range-of-one-number.md`).
const range = (options, from, to) => new Intl.NumberFormat('en', options).formatRange(from, to);
log(range({ signDisplay: 'never' }, -3, 3), range({ signDisplay: 'never' }, 3, 3), range({ maximumFractionDigits: 0 }, 2.9, 3.1), range({ notation: 'compact' }, 1200, 1210), range({}, 0, 0));
for (const locale of ['fr', 'sl', 'ar', 'lv', 'he']) { const rules = new Intl.PluralRules(locale); log(locale, rules.select(1), rules.selectRange(1, 1), rules.selectRange(1, 2)); }
/* all:
"3–3" "~3" "~3" "~1.2K" "~0"
"fr" "one" "one" "other"
"sl" "one" "few" "two"
"ar" "one" "other" "other"
"lv" "one" "one" "other"
"he" "one" "other" "other"
*/
