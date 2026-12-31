// not yet: v8
// An hour of two digits has two for the objects of Temporal, too (ECMA-402 §11.5.5).
const hours = new Intl.DateTimeFormat('en', { hour: '2-digit', hour12: true, timeZone: 'UTC' });
log(hours.format(3661000).replace(/\u202F/g, ' '), hours.format(new Temporal.PlainTime(1, 1, 1)).replace(/\u202F/g, ' '), hours.format(Temporal.PlainDateTime.from('1970-01-01T01:01:01')).replace(/\u202F/g, ' '));
/* v8:
"01 AM" "1 AM" "1 AM"
spidermonkey, javascriptcore, test262:
"01 AM" "01 AM" "01 AM"
*/
