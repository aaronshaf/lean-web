// not yet: v8, spidermonkey, javascriptcore
// In 1867 the clocks of Alaska went back by a whole day, so that a later time has an earlier date there. Temporal's text asserts on its way to a difference that this can't be:
// that it finds the days between two times, and that the days and the hours have the same sign (`sec-temporal-differencezoneddatetime`, step 12, and
// `sec-temporal-combinedateandtimeduration`, step 3).
const change = Temporal.Instant.from('1867-10-19T00:31:13Z').toZonedDateTimeISO('America/Juneau');
const days = (one, two, options) => { try { return one.until(two, { largestUnit: 'day', ...options }).toString(); } catch (error) { return error.name; } };
const all = (one, two) => [{}, { smallestUnit: 'day' }, { smallestUnit: 'day', roundingMode: 'expand' }].map((options) => days(one, two, options));
const before = change.subtract({ hours: 10 }), after = change.add({ hours: 1 });
log(after.toString(), before.toString(), after.epochMilliseconds > before.epochMilliseconds);
log(...all(before, after), ...all(after, before));
log(...all(change.add({ hours: 13 }), change));
log(...all(change.add({ years: 3, hours: 20 }), change));
/* v8:
"1867-10-18T16:33:32-08:58[America/Juneau]" "1867-10-19T05:33:32+15:02[America/Juneau]" true
"RangeError" "RangeError" "RangeError" "RangeError" "RangeError" "RangeError"
"PT11H" "Error" "Error"
"RangeError" "RangeError" "RangeError"
spidermonkey:
"1867-10-18T16:33:32-08:58[America/Juneau]" "1867-10-19T05:33:32+15:02[America/Juneau]" true
"RangeError" "-P2D" "-P3D" "RangeError" "P2D" "P3D"
"RangeError" "RangeError" "RangeError"
"RangeError" "RangeError" "RangeError"
javascriptcore:
"1867-10-18T16:33:32-08:58[America/Juneau]" "1867-10-19T05:33:32+15:02[America/Juneau]" true
"RangeError" "-P1D" "-P2D" "RangeError" "P1D" "P2D"
"PT11H" "PT0S" "P1D"
"RangeError" "-P1096D" "-P1097D"
test262:
"1867-10-18T16:33:32-08:58[America/Juneau]" "1867-10-19T05:33:32+15:02[America/Juneau]" true
stops: assertfailed: CombineDateAndTimeDuration, step 3
*/
