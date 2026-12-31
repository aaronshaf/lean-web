// not yet: v8, spidermonkey, javascriptcore
// The keys `rg` and `sd` say a region by a subdivision (UTS #35 Part 1, Region Override and Unicode Subdivision Identifier): `rg` can have one that is used or a whole region, `gbzzzz`, and `sd` has no whole region. A
// value that is no such subdivision changes nothing. The engines take the first letters of any value, as long as they are a region that there is. The profile of test262 has no `Intl`.
const first = (tag) => new Intl.Locale(tag).getWeekInfo().firstDay;
// The week of the United Kingdom begins on Monday, that of the United States on Sunday.
log(first('en-US'), first('en-US-u-rg-gbzzzz'), first('en-US-u-rg-gbsct'), first('en-US-u-rg-xxzzzz'), first('en-u-sd-gbsct'));
// A subdivision that nobody has heard of, one that was given up, and a whole region for `sd`: 7 by the text.
log(first('en-US-u-rg-gbxxxx'), first('en-US-u-rg-gbuold'), first('en-u-sd-gbzzzz'));
/* v8, spidermonkey, javascriptcore:
7 1 1 7 1
1 1 1
test262:
throws ReferenceError
*/
