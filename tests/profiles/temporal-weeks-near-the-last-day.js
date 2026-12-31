// not yet: v8
// To count weeks behind years and months, these are added in the calendar of the dates (sec-temporal-computenudgewindow of the proposal, step 3). V8 adds them in ISO 8601's, whose years are longer than
// those of the Islamic calendars: so far from now that comes behind the last day that there is.
const weeks = (one, two, calendar) => { try { return Temporal.PlainDate.from(one).withCalendar(calendar).until(Temporal.PlainDate.from(two).withCalendar(calendar), { largestUnit: "year", smallestUnit: "week" }).toString(); } catch (error) { return error.name; } };
for (const calendar of ["islamic-civil", "coptic"]) {
  log(calendar, weeks("+270000-01-01", "+275700-01-01", calendar), weeks("+275700-01-01", "+270000-01-01", calendar), weeks("2020-01-01", "2026-05-20", calendar));
}
/* v8:
"islamic-civil" "RangeError" "-P5874Y11M1W" "P6Y6M4W"
"coptic" "P5699Y11M2W" "-P5699Y11M2W" "P6Y4M2W"
spidermonkey, javascriptcore, test262:
"islamic-civil" "P5874Y11M1W" "-P5874Y11M1W" "P6Y6M4W"
"coptic" "P5699Y11M2W" "-P5699Y11M2W" "P6Y4M2W"
*/
