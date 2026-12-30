// What the lines of `temporal.txt` use, and those about the years of the calendars. It runs before them on all sides, in the engines and in
// the semantics, and each line says one thing: what its call gives, or the name of what it throws.

// A date of a calendar has more to it than its text.
var show = (value) => {
  if (value === null || typeof value !== 'object') return typeof value === 'bigint' ? `${value}n` : String(value);
  const keys = ['era', 'eraYear', 'year', 'month', 'monthCode', 'day'].filter((key) => key in value);
  if (keys.length === 0 || value.calendarId === 'iso8601') return value.toString();
  return `${value} ${keys.map((key) => value[key]).join('/')}`;
};
var say = (call) => {
  let text;
  try {
    text = show(call());
  } catch (error) {
    text = error.name;
  }
  print(text);
};
var several = (value, keys) => keys.split(' ').map((key) => show(value[key])).join(' ');

// A day in a calendar, and what is between it and another one that comes so many days later. It is shown with the other day, for the years between
// them say which row an engine's own answer can have.
var day = (calendar, iso) => Temporal.PlainDate.from(iso).withCalendar(calendar);
var beside = (calendar, iso, days, call) => {
  const other = day(calendar, Temporal.PlainDate.from(iso).add({ days }).toString());
  return `${show(other)} ${show(call(day(calendar, iso), other))}`;
};

// Fields of a date, each its own value, one that is so much larger, or another one.
var own = Symbol('own');
var changes = (date, given) => {
  const found = {};
  for (const [key, change] of Object.entries(given)) {
    found[key] = change === own ? date[key] : typeof change === 'number' ? date[key] + change : change[0];
  }
  return found;
};
var fields = (date, given) => ({ calendar: date.calendarId, ...changes(date, given) });

// A text with something put in at a place, or without the character there.
var broken = (text, place, change) => {
  const at = place % (text.length + 1);
  return text.slice(0, at) + change + text.slice(change === '' ? at + 1 : at);
};

// A year of a calendar: its first day, how long it is, whether it is a leap year, and each month with its code and its length.
var year = (calendar, number) => {
  const first = Temporal.PlainDate.from({ calendar, year: number, month: 1, day: 1 });
  let date = first;
  const months = [];
  for (let month = 1; month <= first.monthsInYear; month += 1) {
    date = Temporal.PlainDate.from({ calendar, year: number, month, day: 1 });
    months.push(`${date.monthCode}:${date.daysInMonth}`);
  }
  const last = date.withCalendar('iso8601').add({ days: date.daysInMonth });
  return [first.withCalendar('iso8601'), first.daysInYear, first.inLeapYear, ...months, last].join(' ');
};
