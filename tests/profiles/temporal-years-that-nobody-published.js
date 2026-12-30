// not yet: javascriptcore
// The proposal "Intl era and monthCode" asks for the years of the calendars of China and Korea as they were published, from 1900 to 2100 and to
// 2050, and leaves those before and behind to an implementation (sec-ecma402-calendar-types). JavaScriptCore has other months there.
const date = (calendar, day) => {
  const x = Temporal.PlainDate.from(day).withCalendar(calendar);
  return x.year + "/" + x.monthCode + "/" + x.day + "/" + x.daysInMonth + "/" + x.daysInYear;
};
log(["0622-07-18", "1868-10-23", "2103-02-08", "3000-06-05"].map((day) => date("chinese", day)).join(" "));
log(["0622-07-18", "1868-10-23", "2103-02-08", "3000-06-05"].map((day) => date("dangi", day)).join(" "));
/* v8, spidermonkey, test262:
"622/M06/2/29/355 1868/M09/8/30/384 2103/M01/2/30/354 3000/M05/11/29/384"
"622/M06/2/29/355 1868/M09/8/30/384 2103/M01/2/30/355 3000/M05/11/29/384"
javascriptcore:
"622/M06/2/30/354 1868/M09/8/29/383 2103/M01/2/29/355 3000/M05/11/29/383"
"622/M06/2/30/354 1868/M09/8/29/383 2103/M01/2/30/355 3000/M05/11/29/383"
*/
