// RegExp Buffer Boundaries, which SpiderMonkey alone has: with the flag `u` or `v`, \A is the start of the input, \z its end, and \Z its end or the
// line terminator before it. Without these flags they are letters.
const test = (source, flags, text) => { try { return new RegExp(source, flags).test(text) ? 'y' : 'n'; } catch (error) { return error.name[0]; } };
log(test('\\Aa', 'u', 'ab'), test('\\Aa', 'u', 'ba'), test('\\Aa', 'um', 'b\na'), test('^a', 'um', 'b\na'));
log(test('a\\z', 'u', 'ba'), test('a\\z', 'u', 'ba\n'), test('a\\z', 'vm', 'a\nb'), test('a$', 'vm', 'a\nb'));
log(['', '\n', '\r', '\r\n', '\u2028', '\n\n', '\n\r', 'b'].map((end) => test('a\\Z', 'v', 'a' + end)).join(''));
log(test('\\A\\p{L}+\\z', 'v', 'ab'), test('(?<=\\Aa)b', 'u', 'ab'), test('(?:\\Aa|b)\\z', 'u', 'cb'), test('\\A', 'u', ''), test('\\z', 'u', ''));
log(test('\\A*', 'u', 'a'), test('[\\A]', 'u', 'A'), test('\\Aa', '', 'Aa'), test('\\A(?<n>a)', '', 'Aa'), test('a\\z', 'i', 'aZ'), test('\\A{2}', '', 'AA'));
/* v8, javascriptcore:
"S" "S" "S" "y"
"S" "S" "S" "y"
"SSSSSSSS"
"S" "S" "S" "S" "S"
"S" "S" "y" "y" "y" "y"
spidermonkey, test262:
"y" "n" "n" "y"
"y" "n" "n" "y"
"yyyyynnn"
"y" "y" "y" "y" "y"
"S" "S" "y" "y" "y" "y"
*/
