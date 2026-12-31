// not yet: v8
// No locale of a List of available ones has an extension (ECMA-402 §9.1), so `en-US-u-va-posix` is `en-US` with a key that the services don't know. In V8 it is a locale of its own, that of `en_US_POSIX` in the locale data.
for (const tag of ['en-US', 'en-US-u-va-posix', 'en-GB-u-va-posix']) log(tag, new Intl.NumberFormat(tag).resolvedOptions().locale, new Intl.NumberFormat(tag).format(1234567.891), Intl.NumberFormat.supportedLocalesOf(tag).join());
/* v8:
"en-US" "en-US" "1,234,567.891" "en-US"
"en-US-u-va-posix" "en-US-u-va-posix" "1234567.891" "en-US-u-va-posix"
"en-GB-u-va-posix" "en-GB-u-va-posix" "1,234,567.891" "en-GB-u-va-posix"
spidermonkey, javascriptcore, test262:
"en-US" "en-US" "1,234,567.891" "en-US"
"en-US-u-va-posix" "en-US" "1,234,567.891" "en-US-u-va-posix"
"en-GB-u-va-posix" "en-GB" "1,234,567.891" "en-GB-u-va-posix"
*/
