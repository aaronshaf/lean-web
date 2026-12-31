// not yet: v8, spidermonkey, javascriptcore
// The locale data have a pattern of its own for the euro in the English of Europe. By UTS #35 the signs in it are those of the locale (Part 1, `#Lateral_Inheritance`), and the name of a currency stands beside a plain number (Part 3,
// `#Currencies`). In the engines the signs are those of the place where the pattern is, and the name stands beside the amount with its symbol. In Germany and Austria they do so with other currencies, too, for which the data have no pattern.
const amount = (locale, currency, currencyDisplay) => new Intl.NumberFormat(locale, { style: 'currency', currency, currencyDisplay }).format(1234.5).replace(/\u00A0/g, ' ');
for (const locale of ['en-GB', 'en-CH', 'en-SE', 'en-AT', 'en-DE']) for (const currency of ['EUR', 'CHF']) log(locale, currency, amount(locale, currency, 'symbol'), amount(locale, currency, 'name'));
/* v8, spidermonkey, javascriptcore:
"en-GB" "EUR" "€1,234.50" "1,234.50 euros"
"en-GB" "CHF" "CHF 1,234.50" "1,234.50 Swiss francs"
"en-CH" "EUR" "€1,234.50" "€1,234.50 euros"
"en-CH" "CHF" "CHF 1'234.50" "1'234.50 Swiss francs"
"en-SE" "EUR" "€1,234.50" "€1,234.50 euros"
"en-SE" "CHF" "1 234,50 CHF" "1 234,50 Swiss francs"
"en-AT" "EUR" "€ 1.234,50" "€ 1.234,50 euros"
"en-AT" "CHF" "CHF 1.234,50" "CHF 1.234,50 Swiss francs"
"en-DE" "EUR" "€1,234.50" "€1,234.50 euros"
"en-DE" "CHF" "CHF 1,234.50" "CHF 1,234.5 Swiss francs0"
test262:
"en-GB" "EUR" "€1,234.50" "1,234.50 euros"
"en-GB" "CHF" "CHF 1,234.50" "1,234.50 Swiss francs"
"en-CH" "EUR" "€1'234.50" "1'234.50 euros"
"en-CH" "CHF" "CHF 1'234.50" "1'234.50 Swiss francs"
"en-SE" "EUR" "€1 234,50" "1 234,50 euros"
"en-SE" "CHF" "1 234,50 CHF" "1 234,50 Swiss francs"
"en-AT" "EUR" "€ 1.234,50" "1.234,50 euros"
"en-AT" "CHF" "CHF 1.234,50" "1.234,50 Swiss francs"
"en-DE" "EUR" "€1.234,50" "1.234,50 euros"
"en-DE" "CHF" "1.234,50 CHF" "1.234,50 Swiss francs"
*/
