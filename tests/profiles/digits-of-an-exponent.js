// The exponent of a number has the digits of its numbering system, and the marks of direction around its minus sign are literals (ECMA-402 §16.5.5, `docs/spec-issues/intl-digits-of-an-exponent.md`).
const scientific = (locale, n) => new Intl.NumberFormat(locale, { notation: 'scientific' }).format(n);
log(scientific('ar-EG', 12345), scientific('hi-u-nu-deva', 12345), scientific('en', 0.00123));
const parts = new Intl.NumberFormat('fa', { notation: 'scientific' }).formatToParts(0.00123);
log(parts.map((part) => part.type).join());
log(new Intl.NumberFormat('th-u-nu-thai', { notation: 'engineering' }).format(-123456));
/* all:
"١٫٢٣٥أس٤" "१.२३५E४" "1.23E-3"
"integer,decimal,fraction,exponentSeparator,literal,exponentMinusSign,exponentInteger"
"-๑๒๓.๔๕๖E๓"
*/
