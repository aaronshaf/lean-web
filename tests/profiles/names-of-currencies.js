// The name of a currency beside a number is that of the number's category in the locale or in any of its parents, before a name for all other numbers and the name that no number is said of (ECMA-402 §16.5.5; UTS #35 Part 3, `#heading-330`).
const name = (locale, currency, number) => new Intl.NumberFormat(locale, { style: 'currency', currency, currencyDisplay: 'name', maximumFractionDigits: 0 }).formatToParts(number).find((part) => part.type === 'currency').value;
for (const [locale, currency] of [['nn', 'RUB'], ['pt-PT', 'CYP'], ['es-CL', 'CLP'], ['es-MX', 'MXN'], ['en-GB', 'USD'], ['fr-CA', 'CAD'], ['ru-UA', 'RUB']]) log(locale, currency, name(locale, currency, 1), name(locale, currency, 2), name(locale, currency, 5));
/* all:
"nn" "RUB" "russisk rubel" "russiske rubler" "russiske rubler"
"pt-PT" "CYP" "Libra cipriota" "Libras cipriotas" "Libras cipriotas"
"es-CL" "CLP" "peso chileno" "pesos chilenos" "pesos chilenos"
"es-MX" "MXN" "peso mexicano" "pesos mexicanos" "pesos mexicanos"
"en-GB" "USD" "US dollar" "US dollars" "US dollars"
"fr-CA" "CAD" "dollar canadien" "dollars canadiens" "dollars canadiens"
"ru-UA" "RUB" "российский рубль" "российских рубля" "российских рублей"
*/
