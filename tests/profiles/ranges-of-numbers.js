// How a range of numbers is written once for both what they have in common (ECMA-402 §16.5.21, UTS #35 Part 3, Collapsing Number Ranges). A unit by its name is there once, however short it is, in the plural form of the range.
// What is left around the digits, a sign with a symbol and a compact form, is one thing: it is there once if it is the same for both and has more than one character. The spaces around the sign are there where the first number
// has something of its own.
const range = (options, from, to, locale = 'en') => new Intl.NumberFormat(locale, options).formatRange(from, to).replace(/\u00A0/g, ' ');
const money = { style: 'currency', currency: 'EUR', maximumFractionDigits: 0 };
const metres = { style: 'unit', unit: 'meter', unitDisplay: 'long' };
log(range(money, 3, 5), range({ ...money, currencyDisplay: 'name' }, 1, 2), range({ ...money, currencyDisplay: 'code' }, 3, 5), range({ ...money, signDisplay: 'always' }, 3, 5));
log(range({ notation: 'compact' }, 3e3, 5e3), range({ notation: 'compact', compactDisplay: 'long' }, 3e3, 5e3), range({ notation: 'compact' }, 3e3, 5e6));
log(range(metres, 0, 1), range(metres, 1, 3, 'ru'), range(metres, -2, -1), range({ style: 'unit', unit: 'degree', unitDisplay: 'narrow' }, 1, 2), range({ style: 'percent' }, 0.1, 0.2));
log(range({}, -5, -3), range({}, -5, 3), range({ signDisplay: 'always' }, 3, 5), range({ notation: 'scientific' }, 3, 5), range({}, 3, 3), range(metres, -3, -3));
/* all:
"€3 – €5" "1–2 euros" "EUR 3–5" "+€3–5"
"3K – 5K" "3–5 thousand" "3K – 5M"
"0–1 meters" "1–3 метра" "-2 – -1 meters" "1–2°" "10% – 20%"
"-5 – -3" "-5 – 3" "+3 – +5" "3E0 – 5E0" "~3" "~-3 meters"
*/
