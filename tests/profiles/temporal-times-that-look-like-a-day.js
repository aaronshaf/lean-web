// not yet: v8
// A time without separators can stand without its `T` where nobody could take it for a date: the early errors of |AnnotatedTime| refuse
// four digits that are a month and a day, and six that are a year and a month. V8 refuses more: six digits that begin with a month and a day.
const time = (text) => { try { return Temporal.PlainTime.from(text).toString(); } catch (e) { return e.name; } };
log(["061557", "123157", "091740", "061557.5", "0615", "202012"].map(time).join(" "));
log(["123456", "200229", "235959", "T061557", "T0615"].map(time).join(" "));
/* v8:
"RangeError RangeError RangeError RangeError RangeError RangeError"
"12:34:56 20:02:29 23:59:59 06:15:57 06:15:00"
spidermonkey, javascriptcore, test262:
"06:15:57 12:31:57 09:17:40 06:15:57.5 RangeError RangeError"
"12:34:56 20:02:29 23:59:59 06:15:57 06:15:00"
*/
