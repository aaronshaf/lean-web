// To round a difference to days, Temporal's text takes the two days around it, and asserts that the time is between them (`sec-temporal-nudgetocalendarunit`, steps 5 and 6) and that they
// are not at the same instant (step 13). Neither is true where clocks go back or leave a day out.
const at = (text) => Temporal.ZonedDateTime.from(text);
const days = (one, two, options) => { try { return one.until(two, { largestUnit: 'day', smallestUnit: 'day', ...options }).toString(); } catch (error) { return error.name; } };
const all = (one, two) => ['trunc', 'expand', 'halfExpand'].map((roundingMode) => days(one, two, { roundingMode }));
// The clocks of Paris go back at three o'clock, to the hour that has just been.
log(...all(at('2002-10-27T02:50:10+02:00[Europe/Paris]'), at('2034-10-29T02:00+01:00[Europe/Paris]')));
log(...all(at('2002-10-27T02:50:10+02:00[Europe/Paris]'), at('2034-10-29T03:00+01:00[Europe/Paris]')));
// At Casey they went ahead by eight hours in the first night of 1969. Backwards from a later day, in days and in weeks.
const back = (one, two, unit) => ['trunc', 'expand', 'halfExpand'].map((roundingMode) => days(one, two, { largestUnit: unit, smallestUnit: unit, roundingMode }));
log(...back(at('1969-01-03T07:00+08:00[Antarctica/Casey]'), at('1969-01-01T10:59+08:00[Antarctica/Casey]'), 'day'));
log(...back(at('1969-02-19T06:59+08:00[Antarctica/Casey]'), at('1969-01-01T13:01+08:00[Antarctica/Casey]'), 'week'));
// Samoa had no December 30 in 2011.
log(...all(at('2012-01-01T12:00[Pacific/Apia]'), at('2011-12-31T12:00[Pacific/Apia]')));
log(...all(at('2012-01-01T12:00[Pacific/Apia]'), at('2011-12-31T06:00[Pacific/Apia]')));
/* v8:
"Error" "Error" "Error"
"P11690D" "P11691D" "P11690D"
"Error" "Error" "Error"
"Error" "Error" "Error"
"Error" "Error" "Error"
"Error" "Error" "Error"
spidermonkey:
"P11690D" "P11691D" "P11690D"
"P11690D" "P11691D" "P11690D"
"-P2D" "-P3D" "-P2D"
"-P7W" "-P8W" "-P7W"
"-P2D" "-P2D" "-P2D"
"-P2D" "-P3D" "-P2D"
javascriptcore:
"P11690D" "P11690D" "P11690D"
"P11690D" "P11691D" "P11690D"
"-P2D" "-P2D" "-P2D"
"-P7W" "-P7W" "-P7W"
"RangeError" "RangeError" "RangeError"
"RangeError" "RangeError" "RangeError"
test262:
stops: assertfailed: NudgeToCalendarUnit, step 5.1.2
*/
