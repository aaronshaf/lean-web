// not yet: javascriptcore
// The words for the two halves of the day are those of the locale data (ECMA-402 §11.5.5 leaves them to the implementation).
const half = (locale, time) => new Intl.DateTimeFormat(locale, { hour: 'numeric', hourCycle: 'h12', timeZone: 'UTC' }).formatToParts(time).find((part) => part.type === 'dayPeriod').value;
for (const locale of ['ko', 'ps', 'ar', 'ja', 'de']) log(locale, half(locale, 3600000), half(locale, 46800000));
/* v8, spidermonkey, test262:
"ko" "오전" "오후"
"ps" "غ.م." "غ.و."
"ar" "ص" "م"
"ja" "午前" "午後"
"de" "AM" "PM"
javascriptcore:
"ko" "AM" "PM"
"ps" "AM" "PM"
"ar" "ص" "م"
"ja" "午前" "午後"
"de" "AM" "PM"
*/
