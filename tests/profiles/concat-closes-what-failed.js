// not yet: v8
// An iterator that throws, or has no `next`, is not closed (§7.4.10, §27.1.3.2.1). `Iterator.concat` closes it in V8.
const steps = (make, next) => {
  const asked = [];
  const iterator = { [Symbol.iterator]() { return this; }, get next() { asked.push('next'); return next; }, get return() { asked.push('return'); return undefined; } };
  try { for (const value of make(iterator)); } catch (error) { asked.push(error.name ?? error); }
  return asked.join();
};
const fails = () => { throw 'mine'; };
log(steps(Iterator.concat, fails), steps(Iterator.concat, undefined));
log(steps((one) => Iterator.from(one).map((x) => x), fails), steps((one) => one, fails));
/* v8:
"next,return,mine" "next,return,TypeError"
"next,mine" "next,mine"
spidermonkey, javascriptcore, test262:
"next,mine" "next,TypeError"
"next,mine" "next,mine"
*/
