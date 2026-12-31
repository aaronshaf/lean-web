// The instants at which clocks in a time zone show a time (§21.4.1.21, GetNamedTimeZoneEpochNanoseconds): none where they jump over it, and two where they
// go back. Temporal takes one of the two, or the time as far away on the other side of the jump.
const ways = ['earlier', 'later', 'compatible', 'reject'];
const at = (zone, time) => ways.map((disambiguation) => {
  try { return Temporal.PlainDateTime.from(time).toZonedDateTime(zone, { disambiguation }).toInstant().toString(); } catch (error) { return error.name; }
});
for (const [zone, times] of [
  ['America/New_York', ['2017-03-12T02:30', '2017-11-05T01:30', '2017-11-05T01:00', '2017-11-05T02:00', '1883-11-18T12:00']],
  ['Europe/Paris', ['2026-03-29T01:59:59.999999999', '2026-03-29T02:00', '2026-03-29T03:00', '2026-10-25T01:59:59', '2026-10-25T02:59:59.999999999', '1911-03-10T23:55']],
  ['Pacific/Apia', ['2011-12-30T12:00', '2011-12-29T23:59', '2011-12-31T00:00', '1892-07-04T12:00']],
  ['Australia/Lord_Howe', ['2026-10-04T02:15', '2026-04-05T01:45']],
  ['Africa/Monrovia', ['1972-01-07T00:30']],
  ['Asia/Manila', ['1844-12-31T12:00']],
  ['America/Juneau', ['1867-10-18T12:00']],
  ['Antarctica/Troll', ['2026-03-29T02:30', '2026-10-25T01:30']],
  ['America/Nuuk', ['2023-03-25T22:30', '2024-03-30T23:30']],
  ['Europe/Dublin', ['2038-03-28T01:30', '2038-10-31T01:30', '9999-03-28T01:30']],
  ['America/Los_Angeles', ['-271821-04-19T00:00', '-271821-04-20T00:00', '+275760-09-12T17:00', '+275760-09-13T00:00']],
]) for (const time of times) log(zone, time, ...at(zone, time));
// A day that begins with a jump, and one with 23 hours, 25 or none.
const day = (zone, date) => { const start = Temporal.PlainDate.from(date).toZonedDateTime(zone); return `${start.offset} ${start.toPlainTime()} ${start.hoursInDay}`; };
log(day('America/Sao_Paulo', '2018-11-04'), day('Europe/Paris', '2026-03-29'), day('Europe/Paris', '2026-10-25'), day('Pacific/Apia', '2011-12-30'));
/* all:
"America/New_York" "2017-03-12T02:30" "2017-03-12T06:30:00Z" "2017-03-12T07:30:00Z" "2017-03-12T07:30:00Z" "RangeError"
"America/New_York" "2017-11-05T01:30" "2017-11-05T05:30:00Z" "2017-11-05T06:30:00Z" "2017-11-05T05:30:00Z" "RangeError"
"America/New_York" "2017-11-05T01:00" "2017-11-05T05:00:00Z" "2017-11-05T06:00:00Z" "2017-11-05T05:00:00Z" "RangeError"
"America/New_York" "2017-11-05T02:00" "2017-11-05T07:00:00Z" "2017-11-05T07:00:00Z" "2017-11-05T07:00:00Z" "2017-11-05T07:00:00Z"
"America/New_York" "1883-11-18T12:00" "1883-11-18T16:56:02Z" "1883-11-18T17:00:00Z" "1883-11-18T16:56:02Z" "RangeError"
"Europe/Paris" "2026-03-29T01:59:59.999999999" "2026-03-29T00:59:59.999999999Z" "2026-03-29T00:59:59.999999999Z" "2026-03-29T00:59:59.999999999Z" "2026-03-29T00:59:59.999999999Z"
"Europe/Paris" "2026-03-29T02:00" "2026-03-29T00:00:00Z" "2026-03-29T01:00:00Z" "2026-03-29T01:00:00Z" "RangeError"
"Europe/Paris" "2026-03-29T03:00" "2026-03-29T01:00:00Z" "2026-03-29T01:00:00Z" "2026-03-29T01:00:00Z" "2026-03-29T01:00:00Z"
"Europe/Paris" "2026-10-25T01:59:59" "2026-10-24T23:59:59Z" "2026-10-24T23:59:59Z" "2026-10-24T23:59:59Z" "2026-10-24T23:59:59Z"
"Europe/Paris" "2026-10-25T02:59:59.999999999" "2026-10-25T00:59:59.999999999Z" "2026-10-25T01:59:59.999999999Z" "2026-10-25T00:59:59.999999999Z" "RangeError"
"Europe/Paris" "1911-03-10T23:55" "1911-03-10T23:45:39Z" "1911-03-10T23:55:00Z" "1911-03-10T23:45:39Z" "RangeError"
"Pacific/Apia" "2011-12-30T12:00" "2011-12-29T22:00:00Z" "2011-12-30T22:00:00Z" "2011-12-30T22:00:00Z" "RangeError"
"Pacific/Apia" "2011-12-29T23:59" "2011-12-30T09:59:00Z" "2011-12-30T09:59:00Z" "2011-12-30T09:59:00Z" "2011-12-30T09:59:00Z"
"Pacific/Apia" "2011-12-31T00:00" "2011-12-30T10:00:00Z" "2011-12-30T10:00:00Z" "2011-12-30T10:00:00Z" "2011-12-30T10:00:00Z"
"Pacific/Apia" "1892-07-04T12:00" "1892-07-03T23:26:56Z" "1892-07-04T23:26:56Z" "1892-07-03T23:26:56Z" "RangeError"
"Australia/Lord_Howe" "2026-10-04T02:15" "2026-10-03T15:15:00Z" "2026-10-03T15:45:00Z" "2026-10-03T15:45:00Z" "RangeError"
"Australia/Lord_Howe" "2026-04-05T01:45" "2026-04-04T14:45:00Z" "2026-04-04T15:15:00Z" "2026-04-04T14:45:00Z" "RangeError"
"Africa/Monrovia" "1972-01-07T00:30" "1972-01-07T00:30:00Z" "1972-01-07T01:14:30Z" "1972-01-07T01:14:30Z" "RangeError"
"Asia/Manila" "1844-12-31T12:00" "1844-12-31T03:56:08Z" "1845-01-01T03:56:08Z" "1845-01-01T03:56:08Z" "RangeError"
"America/Juneau" "1867-10-18T12:00" "1867-10-17T20:57:41Z" "1867-10-17T20:57:41Z" "1867-10-17T20:57:41Z" "1867-10-17T20:57:41Z"
"Antarctica/Troll" "2026-03-29T02:30" "2026-03-29T00:30:00Z" "2026-03-29T02:30:00Z" "2026-03-29T02:30:00Z" "RangeError"
"Antarctica/Troll" "2026-10-25T01:30" "2026-10-24T23:30:00Z" "2026-10-25T01:30:00Z" "2026-10-24T23:30:00Z" "RangeError"
"America/Nuuk" "2023-03-25T22:30" "2023-03-26T00:30:00Z" "2023-03-26T01:30:00Z" "2023-03-26T01:30:00Z" "RangeError"
"America/Nuuk" "2024-03-30T23:30" "2024-03-31T00:30:00Z" "2024-03-31T01:30:00Z" "2024-03-31T01:30:00Z" "RangeError"
"Europe/Dublin" "2038-03-28T01:30" "2038-03-28T00:30:00Z" "2038-03-28T01:30:00Z" "2038-03-28T01:30:00Z" "RangeError"
"Europe/Dublin" "2038-10-31T01:30" "2038-10-31T00:30:00Z" "2038-10-31T01:30:00Z" "2038-10-31T00:30:00Z" "RangeError"
"Europe/Dublin" "9999-03-28T01:30" "9999-03-28T00:30:00Z" "9999-03-28T01:30:00Z" "9999-03-28T01:30:00Z" "RangeError"
"America/Los_Angeles" "-271821-04-19T00:00" "RangeError" "RangeError" "RangeError" "RangeError"
"America/Los_Angeles" "-271821-04-20T00:00" "-271821-04-20T07:52:58Z" "-271821-04-20T07:52:58Z" "-271821-04-20T07:52:58Z" "-271821-04-20T07:52:58Z"
"America/Los_Angeles" "+275760-09-12T17:00" "+275760-09-13T00:00:00Z" "+275760-09-13T00:00:00Z" "+275760-09-13T00:00:00Z" "+275760-09-13T00:00:00Z"
"America/Los_Angeles" "+275760-09-13T00:00" "RangeError" "RangeError" "RangeError" "RangeError"
"-02:00 01:00:00 23" "+01:00 00:00:00 23" "+02:00 00:00:00 25" "+14:00 00:00:00 24"
*/
