// not yet: v8
// `JSON.stringify` indents by a number that is cut to an integer, and where that is below 1 by nothing (§25.5.4): all is in one line then. V8 breaks the lines for a number between 0 and 1.
log(JSON.stringify([1], null, 0.5), JSON.stringify({ a: 1 }, null, Object(0.9)), JSON.stringify([1], null, -0.5), JSON.stringify([1], null, 1.5));
/* v8:
"[\n1\n]" "{\n\"a\": 1\n}" "[1]" "[\n 1\n]"
spidermonkey, javascriptcore, test262:
"[1]" "{\"a\":1}" "[1]" "[\n 1\n]"
*/
