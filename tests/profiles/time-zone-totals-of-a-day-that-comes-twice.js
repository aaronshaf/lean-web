// A total in days, weeks, months or years rests on the same assertions as a difference that is rounded to them (`sec-temporal-totalrelativeduration` of Temporal, step 1.a). Where the clocks went back by a
// whole day, in Alaska in 1867, or left one out, in Samoa in 2011, these do not hold, and each engine gives another number or throws.
const at = (text) => Temporal.ZonedDateTime.from(text);
const total = (one, two, unit) => { try { return one.until(two).total({ unit, relativeTo: one }); } catch (error) { return error.name; } };
const all = (one, two) => ["day", "week", "month", "year"].map((unit) => total(one, two, unit));
const change = Temporal.Instant.from("1867-10-19T00:31:13Z").toZonedDateTimeISO("America/Juneau");
const before = change.subtract({ hours: 10 }), after = change.add({ hours: 1 });
log(...all(before, after));
log(...all(after, before));
log(...all(change.add({ hours: 13 }), change));
log(...all(change.add({ hours: 40 }), change.subtract({ hours: 2 })));
log(...all(change.subtract({ months: 1, hours: 2 }), change.add({ hours: 2 })));
log(...all(change.add({ months: 1, hours: 3 }), change.subtract({ hours: 3 })));
// The earlier of the two is in front of both days, and in front of both months.
log(total(at("1867-10-22T10:32:32-08:58[America/Juneau]"), at("1867-10-18T22:03:32-08:58[America/Juneau]"), "day"), total(at("1867-11-19T01:00-09:01[America/Sitka]"), at("1867-10-18T19:31-09:01[America/Sitka]"), "month"));
// December 30 and December 31 are at one instant.
const january = at("2012-01-01T12:00[Pacific/Apia]");
log(total(january, at("2011-12-31T12:00[Pacific/Apia]"), "day"), ...all(january, at("2011-12-31T11:00[Pacific/Apia]")));
// The same day as a duration of one day backwards.
const day = (duration, relativeTo) => { try { return Temporal.Duration.from(duration).total({ unit: "day", relativeTo }); } catch (error) { return error.name; } };
log(day({ days: -1 }, january), day({ hours: -24 }, january));
log(...all(january, at("2011-12-31T06:30[Pacific/Apia]")));
log(...all(at("2012-01-06T12:00[Pacific/Apia]"), at("2011-12-29T06:30[Pacific/Apia]")));
/* v8:
"RangeError" "RangeError" "RangeError" "RangeError"
"RangeError" "RangeError" "RangeError" "RangeError"
"Error" "Error" "Error" "Error"
-0.875 -0.21875 -0.056451612903225805 -0.0047814207650273225
"Error" 4.395833333333333 1.0364583333333333 0.08492279745685741
-30.625 -4.40625 -0.9765625 -0.08538251366120218
"RangeError" "RangeError"
"Error" "Error" -0.1736111111111111 -0.034722222222222224 -0.0028617216117216115
"Error" "Error"
"Error" -0.2048611111111111 -0.04097222222222222 -0.003376831501831502
-8.229166666666666 -1.1755952380952381 -0.24097222222222223 -0.019860347985347984
spidermonkey:
0.4583333333333333 0.06547619047619048 -0.01747311827956989 0.0012557077625570776
-0.4583333333333333 -0.06547619047619048 -0.04861111111111111 -0.003995433789954338
"RangeError" "RangeError" "RangeError" "RangeError"
-0.875 -0.21875 -0.056451612903225805 -0.0047814207650273225
31.083333333333332 4.395833333333333 1.0364583333333333 0.08492279745685741
-30.625 -4.40625 -0.9765625 -0.08538251366120218
"RangeError" "RangeError"
0 -2.0416666666666665 -0.1736111111111111 -0.034722222222222224 -0.0028617216117216115
0 0
-2.2291666666666665 -0.2048611111111111 -0.04097222222222222 -0.003376831501831502
-8.229166666666666 -1.1755952380952381 -0.24097222222222223 -0.019860347985347984
javascriptcore:
0.4583333333333333 0.057291666666666664 0.014322916666666666 0.001248864668483197
0.2708333333333333 -0.057291666666666664 0.016927083333333332 0.0014759309718437783
-0.2708333333333333 -0.06770833333333333 0.014322916666666666 0.001248864668483197
-0.875 -0.21875 -0.056451612903225805 -0.0047814207650273225
31.083333333333332 4.395833333333333 1.0364583333333333 0.08492279745685741
-30.625 -4.40625 -0.9765625 -0.08538251366120218
-2.520138888888889 -1.007370071684588
"RangeError" "RangeError" -0.1736111111111111 -0.034722222222222224 -0.0028617216117216115
"RangeError" "RangeError"
"RangeError" -0.2048611111111111 -0.04097222222222222 -0.003376831501831502
-8.229166666666666 -1.1755952380952381 -0.24097222222222223 -0.019860347985347984
test262:
stops: assertfailed: CombineDateAndTimeDuration, step 3
*/
