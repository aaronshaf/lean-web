// The names of time zones are those of the time zone database (§21.4.1.23, ECMA-402 §6.5.1), in any case. Temporal keeps the name that it was given, and
// two names are the same time zone where their primary ones are (`sec-temporal-timezoneequals`).
const zone = (name) => new Temporal.ZonedDateTime(0n, name);
const id = (name) => { try { return zone(name).timeZoneId; } catch (error) { return error.name; } };
log(...['europe/paris', 'ASIA/CALCUTTA', 'us/pacific', 'utc', 'gmt', 'etc/gmt+5', 'est5edt', 'nz-chat', 'gb-eire', 'Etc/GMT0'].map(id));
log(...['Europe/Springfield', 'Europe', 'Europe/Paris/', '/Europe/Paris', 'Etc/Unknown', 'Factory', 'localtime', 'posixrules', 'UTC+1', 'PST', 'Ete/GMT', ''].map(id));
const same = (one, two) => zone(one).equals(zone(two));
log(...[['Asia/Calcutta', 'Asia/Kolkata'], ['America/New_York', 'US/Eastern'], ['UTC', 'Etc/UTC'], ['UTC', 'GMT'], ['UTC', 'Etc/GMT0'], ['UTC', 'Zulu'], ['UTC', 'Etc/GMT+0']].map((two) => same(...two)));
// Links that go to another country are zones of their own.
log(...[['Europe/Amsterdam', 'Europe/Brussels'], ['Europe/Oslo', 'Europe/Berlin'], ['Europe/Zagreb', 'Europe/Belgrade'], ['Africa/Accra', 'Africa/Abidjan'],
  ['America/Atikokan', 'America/Panama'], ['Atlantic/Reykjavik', 'Africa/Abidjan'], ['Arctic/Longyearbyen', 'Europe/Berlin']].map((two) => same(...two)));
log(...[['Iceland', 'Atlantic/Reykjavik'], ['Africa/Timbuktu', 'Africa/Bamako'], ['America/Coral_Harbour', 'America/Atikokan'], ['Antarctica/South_Pole', 'Antarctica/McMurdo'],
  ['Atlantic/Jan_Mayen', 'Arctic/Longyearbyen'], ['Pacific/Truk', 'Pacific/Chuuk'], ['Pacific/Yap', 'Pacific/Chuuk'], ['Pacific/Ponape', 'Pacific/Pohnpei']].map((two) => same(...two)));
/* v8, spidermonkey, javascriptcore:
"Europe/Paris" "Asia/Calcutta" "US/Pacific" "UTC" "GMT" "Etc/GMT+5" "EST5EDT" "NZ-CHAT" "GB-Eire" "Etc/GMT0"
"RangeError" "RangeError" "RangeError" "RangeError" "RangeError" "RangeError" "RangeError" "RangeError" "RangeError" "RangeError" "RangeError" "RangeError"
true true true true true true true
false false false false false false false
true true true true true true true true
test262:
"Europe/Paris" "Asia/Calcutta" "US/Pacific" "UTC" "GMT" "Etc/GMT+5" "EST5EDT" "NZ-CHAT" "GB-Eire" "Etc/GMT0"
"RangeError" "RangeError" "RangeError" "RangeError" "RangeError" "Factory" "RangeError" "RangeError" "RangeError" "RangeError" "RangeError" "RangeError"
true true true true true true true
false false false false false false false
true true true true true true true true
*/
