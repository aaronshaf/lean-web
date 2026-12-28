// mode: non-strict
// differs: V8, SpiderMonkey, JavaScriptCore
// open since: 2026-12-28
// By ES2026's text a function in a block evaluates to ~unused~ (§10.2.11, §16.1.7 and §19.2.1.3), which is no value
// that a program can have. In the engines it has no value, as in strict mode.
log(eval('1; { function f() { } }'), eval('{ function f() { } }'), eval('switch (1) { case 1: function g() { } }'));
