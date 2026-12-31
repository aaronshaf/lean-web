// Where all three engines find something in the locale data by another rule than UTS #35 has, and every profile does as they do (DIFFERENCES.md, "Unicode's locale data as every engine reads them"). The data are those of CLDR 48.2.
// By the rules of UTS #35 something in each line would be written otherwise.
const spaces = (text) => text.replace(/[\u00A0\u202F]/g, ' ');
const number = (locale, options, n) => spaces(new Intl.NumberFormat(locale, options).format(n));
// The narrow symbol of a currency is looked for in the parents of a locale before its ordinary one counts for it.
log(number('en-AU', { style: 'currency', currency: 'USD', currencyDisplay: 'narrowSymbol' }, 1), number('ko', { style: 'currency', currency: 'TRY', currencyDisplay: 'narrowSymbol' }, 1));
// There is no other pattern for a currency that has a letter next to the number.
log(number('bn', { style: 'currency', currency: 'CHF', notation: 'compact' }, 1234567));
// Compact patterns are those for Latin digits where a numbering system has none.
log(number('ar-EG', { style: 'currency', currency: 'CHF', notation: 'compact' }, 1234567));
// The pattern for the name of a currency is that of the locale's own numbering system, whichever is in use.
log(number('my-u-nu-latn', { style: 'currency', currency: 'EUR', currencyDisplay: 'name' }, 5));
// Rules of plurals are asked in the order of the alphabet.
log(number('fr', { style: 'unit', unit: 'liter', unitDisplay: 'long', notation: 'scientific' }, 0.015));
// A unit beside a compact form goes by the number before it was rounded, and per cent is a unit there.
log(number('fil', { style: 'unit', unit: 'liter', unitDisplay: 'long', notation: 'compact' }, 1049));
// Without signs an amount has the standard pattern, also where that for accounts is asked for.
log(number('nb', { style: 'currency', currency: 'EUR', currencySign: 'accounting', signDisplay: 'never' }, -5));
// The category of a range that the data do not have is `other`, and a unit in front stands behind what else is there.
const range = (locale, options, from, to) => spaces(new Intl.NumberFormat(locale, options).formatRange(from, to));
log(range('ast', { style: 'unit', unit: 'meter', unitDisplay: 'long' }, 0, 1), range('sw', { style: 'percent', notation: 'compact' }, 12, 14));
// The keys `rg` and `sd` say a region by the first two letters of any value, if there is such a region.
const first = (tag) => new Intl.Locale(tag).getWeekInfo().firstDay;
log(first('en-US'), first('en-US-u-rg-gbzzzz'), first('en-US-u-rg-gbxxxx'), first('en-US-u-rg-gbuold'), first('en-US-u-rg-xxzzzz'), first('en-u-sd-gbzzzz'));
// "o" is "u" in Spanish before 11 alone or with a space behind it, and in Hebrew no hyphen stands before a mark of punctuation of its script, nor before nothing.
const either = new Intl.ListFormat('es', { type: 'disjunction' });
log(['11', '11 kilos', '11.000', '110'].map((last) => either.format(['10', last])).join());
log(['\u05D0', '\u05F2', '8', '\u05F3', ''].map((last) => new Intl.ListFormat('he').format(['a', last]).includes('-')).join());
// A zone without daylight saving time has its standard name for the generic one, and a place stands behind a name only where the clocks show something else than in the zone that stands for the others.
const zone = (timeZone) => new Intl.DateTimeFormat('en', { timeZone, timeZoneName: 'longGeneric' }).formatToParts(0).find((part) => part.type === 'timeZoneName').value;
log(zone('America/Phoenix'), zone('America/Vancouver'), zone('Europe/London'));
// The space in a time is an ordinary one.
log(new Intl.DateTimeFormat('en', { timeStyle: 'short', timeZone: 'UTC' }).format(0).charCodeAt(5));
/* all:
"$1.00" "₺1.00"
"১২ লাCHF"
"‏١٫٢ مليون CHF"
"5.00 ယူရို"
"1,5E-2 litres"
"1K na litro"
"5,00 €"
"0–1 metros" "elfu asilimia 1.2–1.4"
7 1 1 1 7 1
"10 u 11,10 u 11 kilos,10 o 11.000,10 o 110"
"false,false,true,false,false"
"Mountain Standard Time" "Pacific Time" "United Kingdom Time"
32
*/
