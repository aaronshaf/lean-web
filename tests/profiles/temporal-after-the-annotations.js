// not yet: v8
// Behind the annotations of a date nothing can stand (sec-temporal-iso8601grammar of the proposal). V8 does not look there after a year and a
// month, or a month and a day, alone. And the value of an annotation cannot begin with a space, which V8 takes.
const read = (from, text) => { try { from(text); return "+"; } catch (e) { return e.name === "RangeError" ? "-" : e.name; } };
const month = (text) => Temporal.PlainYearMonth.from(text), day = (text) => Temporal.PlainMonthDay.from(text);
const date = (text) => Temporal.PlainDate.from(text);
log(read(month, "2018-02[u-ca=iso8601]"), read(month, "2018-02[foo=bar]x"), read(day, "02-28[foo=bar]"), read(day, "02-28[+01:00] "),
  read(date, "2018-02-01[foo=bar]x"));
log(read(date, "2018-02-01[foo=bar]"), read(date, "2018-02-01[foo= bar]"), read(date, "2018-02-01[u-ca= iso8601]"),
  read(date, "2018-02-01[foo=b ar]"));
log(read((text) => Temporal.Instant.from(text), "2018-02-01T00:00Z[foo= bar]"));
/* v8:
"+" "+" "+" "+" "-"
"+" "+" "-" "-"
"+"
spidermonkey, javascriptcore, test262:
"+" "-" "+" "-" "-"
"+" "-" "-" "-"
"-"
*/
