// not yet: spidermonkey
// Which part of a range belongs to which of its ends (ECMA-402 §16.5.21 leaves it to the implementation): what is written once for both, and a mark of direction next to the sign between them.
const parts = (locale, options, from, to) => new Intl.NumberFormat(locale, options).formatRangeToParts(from, to).map((part) => `${part.type}:${part.source}`).join(' ');
log(parts('en', { style: 'currency', currency: 'EUR', maximumFractionDigits: 0 }, 3, 5));
log(parts('fa', { style: 'currency', currency: 'EUR', maximumFractionDigits: 0 }, -3, 5));
log(parts('en', { minimumFractionDigits: 2 }, 3, 5));
/* v8, javascriptcore, test262:
"currency:startRange integer:startRange literal:shared currency:endRange integer:endRange"
"literal:startRange minusSign:startRange literal:startRange currency:startRange integer:startRange literal:shared currency:endRange integer:endRange"
"integer:startRange decimal:startRange fraction:startRange literal:shared integer:endRange decimal:endRange fraction:endRange"
spidermonkey:
"currency:startRange integer:startRange literal:shared currency:endRange integer:endRange"
"literal:startRange minusSign:startRange literal:startRange currency:startRange integer:startRange literal:endRange currency:endRange integer:endRange"
"integer:startRange decimal:startRange fraction:startRange literal:shared integer:endRange decimal:endRange fraction:endRange"
*/
