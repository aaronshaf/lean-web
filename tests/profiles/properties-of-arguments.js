// not yet: spidermonkey, javascriptcore
// An arguments object is made with its length and its other properties (§10.4.4.6), and its keys are in the order of their making, strings before symbols (§10.1.11.1). SpiderMonkey makes them when they are
// asked for, so one that a program adds comes first. JavaScriptCore has such a one behind the symbol in code that is not strict, and in front of `callee` in strict code.
(function () { arguments.added = 1; log(Reflect.ownKeys(arguments).map(String).join(' ')); })();
(function () { 'use strict'; arguments.added = 1; log(Reflect.ownKeys(arguments).map(String).join(' ')); })();
(function () { log(Reflect.ownKeys(arguments).map(String).join(' ')); })();
/* v8, test262:
"length callee added Symbol(Symbol.iterator)"
"length callee added Symbol(Symbol.iterator)"
"length callee Symbol(Symbol.iterator)"
spidermonkey:
"added length callee Symbol(Symbol.iterator)"
"added length callee Symbol(Symbol.iterator)"
"length callee Symbol(Symbol.iterator)"
javascriptcore:
"length callee Symbol(Symbol.iterator) added"
"length added callee Symbol(Symbol.iterator)"
"length callee Symbol(Symbol.iterator)"
*/
