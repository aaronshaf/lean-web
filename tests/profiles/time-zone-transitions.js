// The next and the previous instant at which the offset of a time zone changes (GetNamedTimeZoneNextTransition and GetNamedTimeZonePreviousTransition of
// Temporal). It is the first nanosecond with the new offset. A change of the letters or of what is daylight saving time alone is none.
const over = (zone, at, direction) => {
  const found = Temporal.Instant.from(at).toZonedDateTimeISO(zone).getTimeZoneTransition(direction);
  return found && found.toString({ timeZoneName: 'never' });
};
for (const [zone, instants] of [
  ['Europe/Paris', ['-271821-04-20T00Z', '1911-03-10T23:50:39Z', '1911-03-10T23:50:39.000000001Z', '2026-06-01T00Z', '2037-12-01T00Z', '2439-12-31T00Z', '+275759-12-31T00Z', '+275760-09-13T00Z']],
  ['Asia/Kathmandu', ['1919-12-31T18:18:44Z', '1985-12-31T18:30Z', '1985-12-31T18:30:00.000000001Z']],
  ['Pacific/Apia', ['1892-07-05T00Z', '2011-12-30T00Z', '2021-04-04T00Z', '2100-01-01T00Z']],
  ['America/Nuuk', ['2023-01-01T00Z', '2023-12-31T00Z']],
  ['Europe/London', ['1968-06-01T00Z', '1971-06-01T00Z', '1941-08-01T00Z']],
  ['Africa/Accra', ['1912-06-01T00Z']],
  ['Asia/Gaza', ['2086-12-01T00Z', '2087-01-01T00Z', '2049-06-01T00Z', '2449-06-01T00Z']],
  ['Etc/GMT-14', ['2026-06-01T00Z']],
  ['UTC', ['2026-06-01T00Z']],
]) for (const at of instants) log(zone, at, over(zone, at, 'next'), over(zone, at, 'previous'));
// All of a year, there and back.
let one = Temporal.ZonedDateTime.from('2026-01-01T00:00[Asia/Gaza]');
const all = [];
for (let i = 0; i < 4; i += 1) { one = one.getTimeZoneTransition('next'); all.push(one.toPlainDate().toString()); }
for (let i = 0; i < 3; i += 1) { one = one.getTimeZoneTransition('previous'); all.push(one.toPlainDate().toString()); }
log(...all);
/* all:
"Europe/Paris" "-271821-04-20T00Z" "1911-03-10T23:50:39+00:00" null
"Europe/Paris" "1911-03-10T23:50:39Z" "1916-06-15T00:00:00+01:00" null
"Europe/Paris" "1911-03-10T23:50:39.000000001Z" "1916-06-15T00:00:00+01:00" "1911-03-10T23:50:39+00:00"
"Europe/Paris" "2026-06-01T00Z" "2026-10-25T02:00:00+01:00" "2026-03-29T03:00:00+02:00"
"Europe/Paris" "2037-12-01T00Z" "2038-03-28T03:00:00+02:00" "2037-10-25T02:00:00+01:00"
"Europe/Paris" "2439-12-31T00Z" "2440-03-25T03:00:00+02:00" "2439-10-30T02:00:00+01:00"
"Europe/Paris" "+275759-12-31T00Z" "+275760-03-30T03:00:00+02:00" "+275759-10-28T02:00:00+01:00"
"Europe/Paris" "+275760-09-13T00Z" null "+275760-03-30T03:00:00+02:00"
"Asia/Kathmandu" "1919-12-31T18:18:44Z" "1986-01-01T00:15:00+05:45" null
"Asia/Kathmandu" "1985-12-31T18:30Z" null "1919-12-31T23:48:44+05:30"
"Asia/Kathmandu" "1985-12-31T18:30:00.000000001Z" null "1986-01-01T00:15:00+05:45"
"Pacific/Apia" "1892-07-05T00Z" "1910-12-31T23:56:56-11:30" "1892-07-04T00:00:00-11:27"
"Pacific/Apia" "2011-12-30T00Z" "2011-12-31T00:00:00+14:00" "2011-09-24T04:00:00-10:00"
"Pacific/Apia" "2021-04-04T00Z" null "2021-04-04T03:00:00+13:00"
"Pacific/Apia" "2100-01-01T00Z" null "2021-04-04T03:00:00+13:00"
"America/Nuuk" "2023-01-01T00Z" "2023-03-25T23:00:00-02:00" "2022-10-29T22:00:00-03:00"
"America/Nuuk" "2023-12-31T00Z" "2024-03-31T00:00:00-01:00" "2023-03-25T23:00:00-02:00"
"Europe/London" "1968-06-01T00Z" "1971-10-31T02:00:00+00:00" "1968-02-18T03:00:00+01:00"
"Europe/London" "1971-06-01T00Z" "1971-10-31T02:00:00+00:00" "1968-02-18T03:00:00+01:00"
"Europe/London" "1941-08-01T00Z" "1941-08-10T02:00:00+01:00" "1941-05-04T03:00:00+02:00"
"Africa/Accra" "1912-06-01T00Z" null "1912-01-01T00:16:08+00:00"
"Asia/Gaza" "2086-12-01T00Z" "2087-03-29T03:00:00+03:00" "2086-10-26T01:00:00+02:00"
"Asia/Gaza" "2087-01-01T00Z" "2087-03-29T03:00:00+03:00" "2086-10-26T01:00:00+02:00"
"Asia/Gaza" "2049-06-01T00Z" "2049-07-10T03:00:00+03:00" "2049-05-29T01:00:00+02:00"
"Asia/Gaza" "2449-06-01T00Z" "2449-10-30T01:00:00+02:00" "2449-03-27T03:00:00+03:00"
"Etc/GMT-14" "2026-06-01T00Z" null null
"UTC" "2026-06-01T00Z" null null
"2026-03-28" "2026-10-24" "2027-03-27" "2027-10-30" "2027-03-27" "2026-10-24" "2026-03-28"
*/
