// not yet: javascriptcore
// The right side of `instanceof` can be an object that is no function and inherits `Symbol.hasInstance` from one (§13.10.2). Nothing is an instance of it, for it cannot be called (§7.3.21). JavaScriptCore throws.
log(({}) instanceof Object.create(function () {}));
log(0 instanceof Object.setPrototypeOf({}, class {}));
try { log(({}) instanceof {}); } catch (error) { log(error.name); }
/* v8, spidermonkey, test262:
false
false
"TypeError"
javascriptcore:
throws TypeError
*/
