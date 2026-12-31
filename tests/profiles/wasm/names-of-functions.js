// not yet: v8, spidermonkey, javascriptcore
// The names of Exported Functions, by the WebAssembly JavaScript Interface their indices (§5.6): of an imported function, and of three builtins, which have no index in the text.
// (module (import "a" "g" (func)) (import "wasm:js-string" "length" …) (import … "concat" …) (import … "charCodeAt" …) (func) and all of them exported)
const text = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
const section = (id, ...items) => [id, items.flat().length + 1, items.length, ...items.flat()];
const W = text("wasm:js-string");
const bytes = Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0,
  ...section(1, [0x60, 0, 0], [0x60, 1, 0x6f, 1, 0x7f], [0x60, 2, 0x6f, 0x6f, 1, 0x64, 0x6f], [0x60, 2, 0x6f, 0x7f, 1, 0x7f]),
  ...section(2, [...text("a"), ...text("g"), 0, 0], [...W, ...text("length"), 0, 1], [...W, ...text("concat"), 0, 2], [...W, ...text("charCodeAt"), 0, 3]),
  ...section(3, [0]), ...section(7, ...[0, 1, 2, 3, 4].map((i) => [...text("f" + i), 0, i])), ...section(10, [2, 0, 0x0b]));
const { exports } = new WebAssembly.Instance(new WebAssembly.Module(bytes, { builtins: ["js-string"] }), { a: { g() {} } });
log(Object.values(exports).map((f) => f.name));
/* v8:
array{ 0: "0" 1: "1" 2: "2" 3: "3" 4: "4" length-e-c: 5 }
spidermonkey:
array{ 0: "0" 1: "8" 2: "9" 3: "6" 4: "4" length-e-c: 5 }
javascriptcore:
array{ 0: "" 1: "" 2: "" 3: "" 4: "4" length-e-c: 5 }
test262:
throws ReferenceError
*/
