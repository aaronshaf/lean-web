// not yet: v8, spidermonkey, javascriptcore
// To round the hours of a difference, Temporal's text takes the day in which they are and asserts that it goes in the direction of the difference (`sec-temporal-nudgetozonedtime`,
// step 8). A day that a time zone left out has no length: Samoa had no December 30 in 2011, and Guam no December 31 in 1844.
const at = (text) => Temporal.ZonedDateTime.from(text);
const hours = (one, two, options) => { try { return one.until(two, { largestUnit: 'day', smallestUnit: 'hour', ...options }).toString(); } catch (error) { return error.name; } };
const all = (one, two) => ['trunc', 'expand', 'halfExpand'].map((roundingMode) => hours(one, two, { roundingMode }));
log(...all(at('2012-01-01T12:00[Pacific/Apia]'), at('2011-12-31T06:30[Pacific/Apia]')));
log(...all(at('2012-01-04T12:00[Pacific/Apia]'), at('2011-12-31T06:30[Pacific/Apia]')));
log(...all(at('1845-01-03T12:00[Pacific/Guam]'), at('1845-01-01T00:30[Pacific/Guam]')));
log(...all(at('2011-12-29T06:30[Pacific/Apia]'), at('2011-12-31T12:00[Pacific/Apia]')));
/* v8, spidermonkey, javascriptcore:
"-P2DT5H" "-P2DT6H" "-P2DT6H"
"-P5DT5H" "-P5DT6H" "-P5DT6H"
"-P3DT11H" "-P3DT12H" "-P3DT12H"
"P2DT5H" "P2DT6H" "P2DT6H"
test262:
stops: assertfailed: NudgeToZonedTime, step 8
*/
