// not yet: v8, spidermonkey, javascriptcore
// The names of sets of builtins, by the WebAssembly JavaScript Interface (§6): "js/string" and "js-string" are the same set, the same name twice makes
// a module invalid, and a set that nobody knows is passed over. The module imports `length` with a type that is not the builtin's.
const text = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
const module = (name) => Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 2, text(name).length + 10, 1, ...text(name), ...text("length"), 0, 0);
for (const builtins of [["js-string"], ["js/string"], ["js-string", "js-string"], ["unknown"]]) {
  try {
    log(builtins, WebAssembly.validate(module("wasm:" + builtins[0]), { builtins }));
  } catch (e) {
    log(builtins, e.name);
  }
}
try {
  log(WebAssembly.validate(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0), { builtins: ["js-string", "js-string"] }));
} catch (e) {
  log(e.name);
}
/* v8:
array{ 0: "js-string" length-e-c: 1 } false
array{ 0: "js/string" length-e-c: 1 } true
array{ 0: "js-string" 1: "js-string" length-e-c: 2 } false
array{ 0: "unknown" length-e-c: 1 } true
true
spidermonkey:
array{ 0: "js-string" length-e-c: 1 } false
array{ 0: "js/string" length-e-c: 1 } true
array{ 0: "js-string" 1: "js-string" length-e-c: 2 } "TypeError"
array{ 0: "unknown" length-e-c: 1 } true
"TypeError"
javascriptcore:
array{ 0: "js-string" length-e-c: 1 } false
array{ 0: "js/string" length-e-c: 1 } true
array{ 0: "js-string" 1: "js-string" length-e-c: 2 } false
array{ 0: "unknown" length-e-c: 1 } true
false
test262:
array{ 0: "js-string" length-e-c: 1 } "ReferenceError"
array{ 0: "js/string" length-e-c: 1 } "ReferenceError"
array{ 0: "js-string" 1: "js-string" length-e-c: 2 } "ReferenceError"
array{ 0: "unknown" length-e-c: 1 } "ReferenceError"
"ReferenceError"
*/
