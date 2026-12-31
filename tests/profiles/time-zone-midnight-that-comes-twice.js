// At Casey the clocks went from two in the morning of March 5 2010 back to eleven at night of March 4, so that this midnight came twice. Temporal's text rounds a time to a day within the day that its date
// names, from the first start of it to the first start of the next one, and asserts that the time is between them (`sec-temporal.zoneddatetime.prototype.round`, step 19.f). See
// docs/spec-issues/temporal-midnight-twice.md.
const said = (time) => time.toString({ timeZoneName: 'never' });
// March 4 for the second time, a quarter to one on March 5 for the second time, and March 4 for the first time.
for (const text of ['2010-03-04T23:10+08:00', '2010-03-05T00:45+08:00', '2010-03-04T23:10+11:00']) {
  const time = Temporal.ZonedDateTime.from(`${text}[Antarctica/Casey]`);
  log(...['floor', 'halfExpand', 'ceil'].map((roundingMode) => said(time.round({ smallestUnit: 'day', roundingMode }))));
}
/* all:
"2010-03-04T00:00:00+11:00" "2010-03-05T00:00:00+11:00" "2010-03-05T00:00:00+11:00"
"2010-03-05T00:00:00+11:00" "2010-03-05T00:00:00+11:00" "2010-03-06T00:00:00+08:00"
"2010-03-04T00:00:00+11:00" "2010-03-05T00:00:00+11:00" "2010-03-05T00:00:00+11:00"
*/
