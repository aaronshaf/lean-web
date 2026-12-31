// not yet: javascriptcore
// `'a' + symbol` throws before the next summand is evaluated (§13.8.1.1, §13.15.3), for a sum goes from left to right. JavaScriptCore evaluates all summands of a sum that begins with a string literal,
// and then throws.
const seen = [];
const say = (value) => { seen.push('evaluated'); return value; };
for (const sum of [() => 'a' + Symbol() + say(1), () => { const a = 'a'; return a + Symbol() + say(1); }, () => 1 + Symbol() + say(1), () => 'a' + { toString() { throw null; } } + say(1)]) {
  seen.length = 0;
  try { sum(); } catch (error) { seen.push(error?.name); }
  log(...seen);
}
/* v8, spidermonkey, test262:
"TypeError"
"TypeError"
"TypeError"
undefined
javascriptcore:
"evaluated" "TypeError"
"TypeError"
"TypeError"
undefined
*/
