// not yet: javascriptcore
// `toString` of a duration rounds its time, and what comes of that is balanced up to days when the duration has years, months or weeks. With
// nine digits nothing is rounded, so the duration is written as it is (sec-temporal.duration.prototype.tostring of the proposal, before the
// largest unit is asked for). In JavaScriptCore 24 hours become a day there, too.
const text = (duration, fractionalSecondDigits) => duration.toString({ fractionalSecondDigits });
log(text(new Temporal.Duration(1, 0, 0, 0, 24), 9), text(new Temporal.Duration(0, 1, 0, 0, 48), 3), text(new Temporal.Duration(0, 0, 0, 0, 24), 9));
log(new Temporal.Duration(1, 0, 0, 0, 24).toString(), text(new Temporal.Duration(1, 0, 0, 0, 24), 8));
/* v8, spidermonkey, test262:
"P1YT24H0.000000000S" "P1M2DT0.000S" "PT24H0.000000000S"
"P1YT24H" "P1Y1DT0.00000000S"
javascriptcore:
"P1Y1DT0.000000000S" "P1M2DT0.000S" "PT24H0.000000000S"
"P1YT24H" "P1Y1DT0.00000000S"
*/
