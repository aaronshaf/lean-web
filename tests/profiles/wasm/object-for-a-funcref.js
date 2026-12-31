// not yet: v8, spidermonkey, javascriptcore
// An object that is no Exported Function, for an import of a global of type funcref. The WebAssembly JavaScript Interface turns the TypeError of the conversion into a
// LinkError (§5, "read the imports"). (module (import "a" "g" (global funcref)))
const bytes = Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 2, 8, 1, 1, 0x61, 1, 0x67, 3, 0x70, 0);
for (const g of [{}, 1, () => 1]) {
  try {
    log(typeof new WebAssembly.Instance(new WebAssembly.Module(bytes), { a: { g } }));
  } catch (e) {
    log(e.name);
  }
}
/* v8, javascriptcore:
"LinkError"
"LinkError"
"LinkError"
spidermonkey:
"TypeError"
"TypeError"
"TypeError"
test262:
"ReferenceError"
"ReferenceError"
"ReferenceError"
*/
