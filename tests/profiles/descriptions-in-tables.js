// What some tables say in words and the steps do not keep (docs/spec-issues/descriptions-in-tables.md).
const attempt = (run) => { try { return run(); } catch (error) { return error.name; } };
// Table 14: "if S is true and the binding cannot be set, this will throw a TypeError". This one is not initialized yet.
log(attempt(() => { 'use strict'; x = 1; let x; }));
// Table 3: an enumerable property "will be enumerated by a for-in enumeration". One of these has a Symbol for its key.
const keys = [];
for (const key in { [Symbol()]: 1, a: 1 }) keys.push(key);
log(keys.join());
// Table 4: "Receiver is used as the this value when evaluating the code". The trap of a Proxy has its handler.
const handler = { get() { return this === handler; } };
log(Reflect.get(new Proxy({}, handler), 'a', {}));
// Table 13: an Iterator Record has "an object that conforms to the iterator interface". This one has no method next.
log(attempt(() => Iterator.prototype.toArray.call({})));
// Table 65: what String.prototype.matchAll iterates with is a RegExp. This one is a plain object.
const plain = { flags: 'g', n: 0, exec() { return this.n++ < 2 ? ['m' + this.n] : null; }, [Symbol.match]: false };
const re = /a/g;
re.constructor = { [Symbol.species]: function () { return plain; } };
log([...re[Symbol.matchAll]('aaa')].join());
/* all:
"ReferenceError"
"a"
true
"TypeError"
"m1,m2"
*/
