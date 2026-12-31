// mode: strict
// not yet: v8
// The value of a `try` whose block throws is that of its `catch`, and undefined when that has none (§14.15.3). V8 gives the last value that the block had, when it was a declaration behind it that threw.
log(eval('try { 1; let a = missing; } catch { }'), eval('try { 1; class A extends missing { } } catch { } finally { }'));
log(eval('try { 1; throw 0; } catch { }'), eval('try { 1; missing; } catch { }'), eval('try { 1; let a = missing; } catch { 2; }'));
/* v8:
1 1
undefined undefined 2
spidermonkey, javascriptcore, test262:
undefined undefined
undefined undefined 2
*/
