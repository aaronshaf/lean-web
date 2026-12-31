// What the lines of `zones.txt` use beside `temporal.js`, and those that go through all time zones. `names` has the names of the time zone database.

// The first change of the clocks in a time zone behind a point in time, or that point where there is none.
var change = (zone, at) => {
  const from = Temporal.Instant.from(at).toZonedDateTimeISO(zone);
  return from.getTimeZoneTransition('next') ?? from;
};
// A time that is so many nanoseconds away from it.
var near = (zone, at, away) => new Temporal.ZonedDateTime(change(zone, at).epochNanoseconds + away, zone);
// What a clock shows then that nobody has changed: there are such times twice, or never.
var clock = (zone, at, away) => {
  const before = new Temporal.ZonedDateTime(change(zone, at).epochNanoseconds - 1n, zone);
  return before.toPlainDateTime().add({ nanoseconds: Number(away) + 1 });
};

// All changes between two points in time, and whether the way back finds the same ones.
var changes = (zone, from, until) => {
  const [first, last] = [from, until].map((at) => Temporal.Instant.from(at));
  const start = first.toZonedDateTimeISO(zone);
  const found = [];
  for (let at = start.getTimeZoneTransition('next'); at !== null && at.epochNanoseconds < last.epochNanoseconds; at = at.getTimeZoneTransition('next')) {
    found.push(at.toString({ timeZoneName: 'never' }));
  }
  const back = [];
  for (let at = last.toZonedDateTimeISO(zone).getTimeZoneTransition('previous'); at !== null && at.epochNanoseconds > first.epochNanoseconds;
    at = at.getTimeZoneTransition('previous')) {
    back.unshift(at.toString({ timeZoneName: 'never' }));
  }
  return [start.offset, ...found, String(found) === String(back) ? 'and back' : `but back ${back}`].join(' ');
};

// Those of the names in one part of them that are the same time zone as this one.
var same = (zone, part) => {
  const one = new Temporal.ZonedDateTime(0n, zone);
  const others = names.slice(part * 50, part * 50 + 50);
  return [one.timeZoneId, ...others.filter((name) => one.equals(new Temporal.ZonedDateTime(0n, name)))].join(' ');
};
