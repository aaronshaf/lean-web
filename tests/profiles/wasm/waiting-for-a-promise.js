// not yet: v8, spidermonkey, javascriptcore
// Calls that return a promise and imports that wait for one (WebAssembly's proposal for JavaScript Promise Integration, `document/js-api/index.bs`, JavaScript Promise Integration, 16 to 19): an argument that
// cannot be converted rejects the promise, a result that is a promise is waited for, only a call without a frame of JavaScript in it can wait, and PromiseResolve asks a promise for its `constructor`.
// (module (import "m" "f" (func $f (param i32) (result i32))) (import "m" "js" (func $js (param i32) (result i32))) (import "m" "v" (func $v (result v128))) (import "m" "g" (global externref))
//   (export "f" (func $f)) (func (export "g") (param i32) (result i32) (call $f (local.get 0))) (func (export "h") (param i32) (result i32) (call $js (local.get 0)))
//   (func (export "v") (drop (call $v))) (func (export "p") (result externref) (global.get 0)))
const bytes = Uint8Array.of(
  0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 0x11, 4, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 0, 1, 0x7b, 0x60, 0, 0, 0x60, 0, 1, 0x6f, 2, 0x1b, 4, 1, 0x6d, 1, 0x66, 0, 0, 1, 0x6d, 2, 0x6a,
  0x73, 0, 0, 1, 0x6d, 1, 0x76, 0, 1, 1, 0x6d, 1, 0x67, 3, 0x6f, 0, 3, 5, 4, 0, 0, 2, 3, 7, 0x15, 5, 1, 0x66, 0, 0, 1, 0x67, 0, 3, 1, 0x68, 0, 4, 1, 0x76, 0, 5, 1, 0x70, 0,
  6, 0xa, 0x1a, 4, 6, 0, 0x20, 0, 0x10, 0, 0xb, 6, 0, 0x20, 0, 0x10, 1, 0xb, 5, 0, 0x10, 2, 0x1a, 0xb, 4, 0, 0x23, 0, 0xb);
const { promising, Suspending } = WebAssembly;
let answer;
let calls = 0;
const f = new Suspending(() => ((calls += 1), answer()));
const v = new Suspending(() => { calls += 1; });
const g = Promise.resolve(11);
const { exports } = new WebAssembly.Instance(new WebAssembly.Module(bytes), { m: { f, js: (x) => exports.g(x), v, g } });
const say = async (what, run) => {
  calls = 0;
  let promise;
  try {
    promise = run();
  } catch (e) {
    return log(what, "throws", e?.name ?? e, calls);
  }
  await promise.then((x) => log(what, "gives", typeof x, calls), (e) => log(what, "rejects", e?.name ?? e, calls));
};
const all = async () => {
  answer = () => 1;
  await say("an argument", () => promising(exports.g)({ valueOf() { throw "no"; } }));
  await say("a promise", () => promising(exports.p)());
  await say("the import itself", () => promising(exports.f)(1));
  await say("through JavaScript", () => promising(exports.h)(1));
  await say("a vector", () => promising(exports.v)());
  await say("a vector, no promise", () => exports.v());
  answer = () => Object.defineProperty(Promise.resolve(1), "constructor", { get() { log("constructor"); return Promise; } });
  await say("its constructor", () => promising(exports.g)(1));
};
all();
/* v8:
"an argument" "throws" "no" 0
"a promise" "gives" "object" 0
"the import itself" "gives" "number" 1
"through JavaScript" "rejects" "SuspendError" 0
"a vector" "rejects" "TypeError" 0
"a vector, no promise" "throws" "TypeError" 0
"constructor"
"its constructor" "gives" "number" 1
spidermonkey:
"an argument" "rejects" "no" 0
"a promise" "gives" "number" 0
"the import itself" "gives" "number" 1
"through JavaScript" "rejects" "SuspendError" 0
"a vector" "rejects" "TypeError" 1
"a vector, no promise" "throws" "SuspendError" 0
"constructor"
"its constructor" "gives" "number" 1
javascriptcore:
"an argument" "rejects" "no" 0
"a promise" "gives" "number" 0
"the import itself" "rejects" "SuspendError" 0
"through JavaScript" "rejects" "SuspendError" 1
"a vector" "rejects" "TypeError" 0
"a vector, no promise" "throws" "TypeError" 0
"its constructor" "gives" "number" 1
test262:
throws ReferenceError
*/
