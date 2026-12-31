// not yet: javascriptcore
// `Iterator.from` wraps an iterator that does not inherit from %Iterator.prototype%, and the prototype of these wrappers has `next` and `return` and nothing else (§27.1.3.2.2.1). In JavaScriptCore it has a
// %Symbol.toStringTag% of its own, too; the same text comes by inheritance everywhere.
const prototype = Object.getPrototypeOf(Iterator.from({ next() { return { done: true }; } }));
log(Reflect.ownKeys(prototype).map(String).join(' '), prototype[Symbol.toStringTag]);
/* v8, spidermonkey, test262:
"next return" "Iterator"
javascriptcore:
"next return Symbol(Symbol.toStringTag)" "Iterator"
*/
