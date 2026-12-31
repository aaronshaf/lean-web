// not yet: javascriptcore
// The time of a duration is less than 2 ** 53 seconds (sec-temporal-isvalidduration of the proposal). JavaScriptCore takes the nanoseconds as an integer of 128 bits without looking at the
// highest one, so that a number a little below 2 ** 128 becomes a small one with the other sign.
const given = (duration) => { try { return duration().toString(); } catch (error) { return error.name; } };
const near = 2 ** 128 - 2 ** 75;
log(given(() => Temporal.Duration.from({ nanoseconds: near })), given(() => new Temporal.Duration(0, 0, 0, 0, 0, 0, 0, 0, 0, -near)));
log(given(() => Temporal.Duration.from({ nanoseconds: 2 ** 128 - 238 * 2 ** 75 })), given(() => Temporal.Duration.from({ nanoseconds: 2 ** 128 - 239 * 2 ** 75 })));
log(given(() => Temporal.Duration.compare({ nanoseconds: near }, {hours: 0 })), given(() => Temporal.PlainTime.from("00:00").add({ nanoseconds: near })));
log(given(() => Temporal.Duration.from({ microseconds: near })), given(() => Temporal.Duration.from({ nanoseconds: 2 ** 127 })), given(() => Temporal.Duration.from({ nanoseconds: 2 ** 128 })));
/* v8, spidermonkey, test262:
"RangeError" "RangeError"
"RangeError" "RangeError"
"RangeError" "RangeError"
"RangeError" "RangeError" "RangeError"
javascriptcore:
"-PT37778931862957.161709568S" "PT37778931862957.161709568S"
"-PT8991385783383804.486877184S" "RangeError"
"-1" "04:17:22.838290432"
"RangeError" "RangeError" "RangeError"
*/
