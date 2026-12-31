// not yet: v8, javascriptcore
// What stands between hours, minutes and seconds (ECMA-402 §13.2.3 leaves it to the locale data): the sign that the locale has for its numbering system (UTS #35 Part 3, Number Symbols, `timeSeparator`).
const clock = (locale) => new Intl.DurationFormat(locale, { style: 'digital' }).format({ hours: 1, minutes: 2, seconds: 3 });
log(clock('en'), clock('fa'), clock('ar-EG'), clock('en-u-nu-arabext'), clock('ur-u-nu-arabext'), clock('da'));
/* v8:
"1:02:03" "۱:۰۲:۰۳" "١:٠٢:٠٣" "۱٫۰۲٫۰۳" "۱:۰۲:۰۳" "1.02.03"
spidermonkey, test262:
"1:02:03" "۱:۰۲:۰۳" "١:٠٢:٠٣" "۱٫۰۲٫۰۳" "۱٫۰۲٫۰۳" "1.02.03"
javascriptcore:
"1:02:03" "۱:۰۲:۰۳" "١:٠٢:٠٣" "۱:۰۲:۰۳" "۱:۰۲:۰۳" "1.02.03"
*/
