// not yet: v8, spidermonkey, javascriptcore
// The keys `rg` and `sd` of a locale say its region by the letters at the beginning of their value, in the canonical form of a region (ECMA-402 §15.5.7, §15.5.8): RU for `suzzzz`, and DE for `ddzzzz`. In the engines a region that
// is not in use any more, or never was, says nothing, and the locale has the hours of its own region.
const hours = (tag) => new Intl.Locale(tag).getHourCycles()[0];
log(hours('en-US'), hours('en-GB'), hours('en-US-u-rg-gbzzzz'));
log(hours('en-US-u-rg-suzzzz'), hours('en-US-u-rg-ddzzzz'), hours('en-US-u-rg-826zzzz'), hours('en-US-u-rg-xxzzzz'), hours('en-u-sd-xxzzzz'));
/* v8, spidermonkey, javascriptcore:
"h12" "h23" "h23"
"h12" "h12" "h12" "h12" "h12"
test262:
"h12" "h23" "h23"
"h23" "h23" "h23" "h12" "h23"
*/
