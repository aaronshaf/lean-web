// not yet: v8, spidermonkey, javascriptcore
// A global of a type that JavaScript has no value for (v128, exnref, (ref exn)), and a value that is no Global. The WebAssembly JavaScript Interface has a LinkError for
// v128 (§5, "read the imports", step 6.6.2.3) and nothing for the other two (docs/spec-issues/wasm-js-exnref-imports.md). (module (import "a" "g" (global <type>)))
const importing = (...type) => Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 2, 7 + type.length, 1, 1, 0x61, 1, 0x67, 3, ...type, 0);
for (const type of [[0x7b], [0x69], [0x64, 0x69]]) {
  for (const g of [null, 1]) {
    try {
      log(typeof new WebAssembly.Instance(new WebAssembly.Module(importing(...type)), { a: { g } }));
    } catch (e) {
      log(e.name);
    }
  }
}
/* v8, javascriptcore:
"LinkError"
"LinkError"
"LinkError"
"LinkError"
"LinkError"
"LinkError"
spidermonkey:
"LinkError"
"TypeError"
"TypeError"
"TypeError"
"TypeError"
"TypeError"
test262:
"ReferenceError"
"ReferenceError"
"ReferenceError"
"ReferenceError"
"ReferenceError"
"ReferenceError"
*/
