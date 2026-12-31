// A locale has a pattern for each number, and not one for all of them (ECMA-402 §16.5.4, §16.5.5 and §16.5.21, `docs/spec-issues/intl-pattern-of-a-number.md`): with and without digits, with the plural form that goes with them, and
// with a space where a digit is next to a code.
const spaces = (text) => text.replace(/[\u00A0\u202F]/g, ' ');
const each = (locale, options, numbers) => { const format = new Intl.NumberFormat(locale, options); log(...numbers.map((n) => spaces(format.format(n)))); };
each('he', { style: 'unit', unit: 'day', unitDisplay: 'long' }, [1, 2, 3, -2]);
each('fr', { notation: 'compact', compactDisplay: 'long' }, [1.2e6, 2e6, 3e9]);
each('en', { style: 'currency', currency: 'USD', currencyDisplay: 'name' }, [1, 2]);
each('en', { style: 'currency', currency: 'USD', currencyDisplay: 'name', maximumFractionDigits: 0 }, [1, 2]);
each('de', { style: 'currency', currency: 'EUR', notation: 'compact' }, [1234, 1234567, 1e9]);
each('en', { style: 'currency', currency: 'CHF' }, [5, -5]);
// Letters on both sides of the digits, a word that stands in front in ranges, and the sign of a number that is only near.
log(new Intl.NumberFormat('my', { notation: 'compact', compactDisplay: 'long' }).formatToParts(1e6).map((part) => part.type).join());
const miles = new Intl.NumberFormat('en', { style: 'unit', unit: 'mile', unitDisplay: 'long' });
log(miles.formatRange(0.5, 1), miles.formatRange(1, 1), miles.formatRange(-1, -1));
/* all:
"1 יום" "יומיים" "3 ימים" "יומיים"
"1,2 million" "2 millions" "3 milliards"
"1.00 US dollars" "2.00 US dollars"
"1 US dollar" "2 US dollars"
"1234 €" "1,2 Mio. €" "1 Mrd. €"
"CHF 5.00" "-CHF 5.00"
"integer,literal,compact"
"0.5–1 miles" "~1 mile" "~-1 mile"
*/
