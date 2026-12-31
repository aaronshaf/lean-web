// not yet: v8, spidermonkey, javascriptcore
// With `formatMatcher: "basic"` the format for some options is that of BasicFormatMatcher (ECMA-402 §11.1.2 CreateDateTimeFormat, §11.5.2), which takes one of the formats of the locale and leaves nothing out. The engines read the option and find the same
// format as without it.
const date = (locale, options) => ['basic', 'best fit'].map((formatMatcher) => new Intl.DateTimeFormat(locale, { ...options, formatMatcher, timeZone: 'UTC' }).format(1e12).replace(/\u202F/g, ' '));
for (const locale of ['en', 'de']) log(locale, ...date(locale, { weekday: 'long', hour: 'numeric' }), ...date(locale, { month: 'short', hour: 'numeric', minute: 'numeric' }));
/* v8, spidermonkey, javascriptcore:
"en" "Sunday 1 AM" "Sunday 1 AM" "Sep, 1:46 AM" "Sep, 1:46 AM"
"de" "Sonntag, 01 Uhr" "Sonntag, 01 Uhr" "Sep, 01:46" "Sep, 01:46"
test262:
"en" "Sunday, September 9, 2001 at 1:46:40 AM" "Sunday 1 AM" "9/9/2001, 1:46:40 AM" "Sep, 1:46 AM"
"de" "Sonntag, 9. September 2001 um 01:46:40" "Sonntag, 01 Uhr" "9.9.2001, 01:46:40" "Sep, 01:46"
*/
