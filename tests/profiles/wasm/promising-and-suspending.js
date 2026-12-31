// not yet: v8, spidermonkey, javascriptcore
// What `WebAssembly.promising` and `WebAssembly.Suspending` make (WebAssembly's proposal for JavaScript Promise Integration, `document/js-api/index.bs`, JavaScript Promise Integration, 15 and 18): a built-in
// function with the length 1 and no name, of any function that a module exports; and an object with the prototype of the new target, of any function.
// (module (func (export "id") (param i32) (result i32) (local.get 0)))
const bytes = Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 6, 1, 0x60, 1, 0x7f, 1, 0x7f, 3, 2, 1, 0, 7, 6, 1, 2, 0x69, 0x64, 0, 0, 10, 6, 1, 4, 0, 0x20, 0, 0x0b);
const { id } = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
const { promising, Suspending } = WebAssembly;
const made = promising(id);
log(made.length, made.name, Object.getPrototypeOf(made) === Function.prototype, promising(id) === promising(id));
log(promising.length, promising.name, Suspending.length, Suspending.name);
for (const f of [() => promising(made), () => promising(() => 1), () => new Suspending(id), () => new Suspending({}), () => Suspending(id)]) {
  try {
    f();
    log("made");
  } catch (e) {
    log(e.name);
  }
}
class Own extends Suspending {}
log(Object.getPrototypeOf(new Own(() => 1)) === Own.prototype, Object.prototype.toString.call(new Suspending(() => 1)));
/* v8:
1 "0" true false
1 "promising" 1 "Suspending"
"made"
"TypeError"
"TypeError"
"TypeError"
"TypeError"
false "[object WebAssembly.Suspending]"
spidermonkey:
0 "" true false
1 "promising" 1 "Suspending"
"TypeError"
"TypeError"
"made"
"TypeError"
"TypeError"
true "[object Object]"
javascriptcore:
1 "WebAssembly.promising" true false
0 "promising" 1 "WebAssembly.Suspending"
"TypeError"
"TypeError"
"made"
"TypeError"
"TypeError"
false "[object Object]"
test262:
throws ReferenceError
*/
