// mode: non-strict
// differs: V8, SpiderMonkey, JavaScriptCore
// No engine asks a second time whether the object has the name before it reads it. The standard does (§9.1.1.2.6,
// GetBindingValue of an Object Environment Record), and so does test262.
with (trace('object', { x: 1 })) { x; }
