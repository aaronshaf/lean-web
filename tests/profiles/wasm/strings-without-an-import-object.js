// not yet: v8, spidermonkey, javascriptcore
// Imported strings without an import object. By the WebAssembly JavaScript Interface a module with imports and no import object is a TypeError (§5, "read the
// imports", step 1), whatever they are. (module (import "s" "hello" (global $g (ref extern))) (export "e" (global $g)))
const text = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
const bytes = Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 2, 13, 1, ...text("s"), ...text("hello"), 3, 0x64, 0x6f, 0, 7, 5, 1, ...text("e"), 3, 0);
const module = new WebAssembly.Module(bytes, { importedStringConstants: "s" });
log(WebAssembly.Module.imports(module).length);
log(new WebAssembly.Instance(module, {}).exports.e.value);
try {
  log(new WebAssembly.Instance(module).exports.e.value);
} catch (e) {
  log(e.name);
}
/* v8:
0
"hello"
"hello"
spidermonkey, javascriptcore:
0
"hello"
"TypeError"
test262:
throws ReferenceError
*/
