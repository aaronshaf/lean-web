// A local time that clocks jump over, after the last instant that there is. Temporal's text looks for the jump, and says that the times around it are instants (the `!` in
// `sec-temporal-disambiguatepossibleepochnanoseconds`, steps 6, 7, 8 and 10); for the first one of a day it doesn't look whether it is (`sec-temporal-getstartofday`, step 5). See
// docs/spec-issues/temporal-end-of-time.md.
const say = (f) => { try { return f().toString(); } catch (error) { return error.name; } };
for (const disambiguation of ['compatible', 'earlier', 'later', 'reject']) {
  log(say(() => Temporal.ZonedDateTime.from('+275760-10-05T02:30[Australia/Sydney]', { disambiguation })), say(() => Temporal.ZonedDateTime.from({
    year: 275761, month: 3, day: 8, hour: 2, minute: 30, timeZone: 'America/New_York' }, { disambiguation })));
}
// A day that starts at one in the morning.
log(say(() => Temporal.ZonedDateTime.from('+275761-04-24[Africa/Cairo]')), say(() => Temporal.ZonedDateTime.from('+275761-03-08[America/Havana]')),
  say(() => Temporal.ZonedDateTime.from('+275761-03-14[America/Havana]')));
// The last jumps before the end of time.
log(say(() => Temporal.ZonedDateTime.from('+275760-09-07T00:30[America/Santiago]')), say(() => Temporal.ZonedDateTime.from('+275760-09-07[America/Santiago]')),
  say(() => Temporal.ZonedDateTime.from('+275760-09-14[America/Santiago]')), say(() => Temporal.ZonedDateTime.from('+275760-04-25[Africa/Cairo]')));
/* all:
"RangeError" "RangeError"
"RangeError" "RangeError"
"RangeError" "RangeError"
"RangeError" "RangeError"
"RangeError" "RangeError" "RangeError"
"+275760-09-07T01:30:00-03:00[America/Santiago]" "+275760-09-07T01:00:00-03:00[America/Santiago]" "RangeError" "+275760-04-25T01:00:00+03:00[Africa/Cairo]"
*/
