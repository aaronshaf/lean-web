// not yet: v8, spidermonkey, javascriptcore
// `apply` reads all elements of an array-like object, and then calls the function (§7.3.19, §20.2.3.1). The standard has no limit for them, so an implementation says in its own way that it has one. All three
// look at the length first and throw a RangeError without having read anything: V8 from 2^27 + 1 on, SpiderMonkey from 500,001, and JavaScriptCore from what does not fit on the stack. Here the elements are
// read, one after the other.
let count = 0;
const like = (length) => new Proxy({}, { get(target, key) {
  if (key === 'length') return length;
  count += 1;
  if (count === 3) throw new EvalError();
} });
const called = (call, length) => {
  count = 0;
  try { call(like(length)); } catch (error) { return `${error.name} after ${count}`; }
  return `called with ${count}`;
};
for (const length of [2, 100, 2 ** 53 - 1]) {
  log(called((list) => (() => 0).apply(0, list), length), called((list) => Reflect.apply(() => 0, 0, list), length), called((list) => Reflect.construct(class { }, list), length));
}
/* v8, spidermonkey, javascriptcore:
"called with 2" "called with 2" "called with 2"
"EvalError after 3" "EvalError after 3" "EvalError after 3"
"RangeError after 0" "RangeError after 0" "RangeError after 0"
test262:
"called with 2" "called with 2" "called with 2"
"EvalError after 3" "EvalError after 3" "EvalError after 3"
"EvalError after 3" "EvalError after 3" "EvalError after 3"
*/
