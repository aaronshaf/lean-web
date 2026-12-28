// mode: non-strict
// differs: V8
// V8 looks up what the initializer names before the variable it is for. The standard resolves the variable first
// (§14.3.2.1).
var x, y;
with (trace('object', {})) { var x = y; }
