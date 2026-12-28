// mode: strict
// not yet: spidermonkey, javascriptcore
// After ES2026, a limit that is no safe integer is a RangeError.
log(Iterator.from([]).take(2 ** 60));
/* v8, test262:
IteratorHelper{ }
spidermonkey, javascriptcore:
throws RangeError
*/
