// not yet: v8, javascriptcore
// The year that comes with a month and a day of the ISO 8601 calendar only says whether there is a February 29, so it can be any integer (sec-temporal-calendarmonthdaytoisoreferencedate of the
// proposal). V8 and JavaScriptCore take the nearest year that 32 bits can hold, which is a leap year only in the past. With `reject` V8 has no February 29 in any of these years.
const day = (year, overflow) => { try { return Temporal.PlainMonthDay.from({ year, month: 2, day: 29 }, { overflow }).toString(); } catch (error) { return error.name; } };
for (const year of [2 ** 31 - 4, 2 ** 31, 2 ** 40, 1e300, 2 ** 31 + 1, -(2 ** 31), -(2 ** 31) - 4, -(2 ** 31) - 1, -(2 ** 40) - 1]) log(year, day(year, "reject"), day(year, "constrain"));
log(Temporal.PlainMonthDay.from("02-29").with({ year: 2 ** 31 }).toString(), Temporal.PlainMonthDay.from("02-29").with({ year: -(2 ** 31) - 1 }).toString());
/* v8:
2147483644 "02-29" "02-29"
2147483648 "RangeError" "02-28"
1099511627776 "RangeError" "02-28"
1e+300 "RangeError" "02-28"
2147483649 "RangeError" "02-28"
-2147483648 "02-29" "02-29"
-2147483652 "RangeError" "02-29"
-2147483649 "RangeError" "02-29"
-1099511627777 "RangeError" "02-29"
"02-28" "02-29"
spidermonkey, test262:
2147483644 "02-29" "02-29"
2147483648 "02-29" "02-29"
1099511627776 "02-29" "02-29"
1e+300 "02-29" "02-29"
2147483649 "RangeError" "02-28"
-2147483648 "02-29" "02-29"
-2147483652 "02-29" "02-29"
-2147483649 "RangeError" "02-28"
-1099511627777 "RangeError" "02-28"
"02-29" "02-28"
javascriptcore:
2147483644 "02-29" "02-29"
2147483648 "RangeError" "02-28"
1099511627776 "RangeError" "02-28"
1e+300 "RangeError" "02-28"
2147483649 "RangeError" "02-28"
-2147483648 "02-29" "02-29"
-2147483652 "02-29" "02-29"
-2147483649 "02-29" "02-29"
-1099511627777 "02-29" "02-29"
"02-28" "02-29"
*/
