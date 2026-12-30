// not yet: spidermonkey
// When a month and a day come with a year, they are those of a date in this year: a leap month that the year does not have is the month before in
// China's calendar, and the one behind in the Hebrew one (sup-temporal-nonisomonthdaytoisoreferencedate of the proposal "Intl era and
// monthCode"). SpiderMonkey keeps the leap month.
const day = (calendar, year, monthCode) => {
  const x = Temporal.PlainMonthDay.from({ calendar, year, monthCode, day: 14 });
  return x.monthCode + "-" + x.day;
};
log(day("chinese", 2005, "M02L"), day("chinese", 2004, "M02L"), day("hebrew", 5783, "M05L"), day("hebrew", 5784, "M05L"));
/* v8, javascriptcore, test262:
"M02-14" "M02L-14" "M06-14" "M05L-14"
spidermonkey:
"M02L-14" "M02L-14" "M05L-14" "M05L-14"
*/
