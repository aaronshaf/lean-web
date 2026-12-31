// not yet: v8, javascriptcore
// The parts of a second are added up as mathematical values (ECMA-402 §13.5.7), however large they are, and minutes that are nothing and not wanted leave hours and seconds alone, which are two elements of a list then (§13.5.12, §13.5.15).
const digital = new Intl.DurationFormat('en', { style: 'digital' });
log(digital.format({ milliseconds: 1e13 }), digital.format({ milliseconds: 2 ** 60 }), digital.format({ nanoseconds: 2 ** 60 }), digital.format({ seconds: 1, microseconds: 2 ** 55 }));
log(new Intl.DurationFormat('en', { minutes: 'numeric', minutesDisplay: 'auto' }).format({ hours: 1, seconds: 5 }));
/* v8:
"0:00:9223372036.854775808" "0:00:9223372036.854775808" "0:00:1152921504.606846976" "0:00:9223372035.854775808"
"1 hr:05"
spidermonkey, test262:
"0:00:10000000000" "0:00:1152921504606846.976" "0:00:1152921504.606846976" "0:00:36028797019.963968"
"1 hr, 05"
javascriptcore:
"0:00:10000000000" "0:00:1152921504606846.976" "0:00:1152921504.606846976" "0:00:36028797019.963968"
"1 hr, 0:05"
*/
