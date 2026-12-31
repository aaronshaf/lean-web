// not yet: javascriptcore
// A point in time belongs to the millisecond that it is in, also before 1970 (Temporal, `sec-formatdatetime` and the operations around it: the floor of its nanoseconds).
const format = new Intl.DateTimeFormat('en', { hour: 'numeric', minute: 'numeric', second: 'numeric', fractionalSecondDigits: 3, timeZone: 'UTC' });
for (const time of ['1969-12-31T23:59:59.9995', '1969-12-31T23:59:59.0005', '1970-01-01T00:00:00.0005']) log(format.format(Temporal.PlainDateTime.from(time)).replace(/\u202F/g, ' '), format.format(Temporal.Instant.from(time + 'Z')).replace(/\u202F/g, ' '));
/* v8, spidermonkey, test262:
"11:59:59.999 PM" "11:59:59.999 PM"
"11:59:59.000 PM" "11:59:59.000 PM"
"12:00:00.000 AM" "12:00:00.000 AM"
javascriptcore:
"12:00:00.000 AM" "12:00:00.000 AM"
"11:59:59.001 PM" "11:59:59.001 PM"
"12:00:00.000 AM" "12:00:00.000 AM"
*/
