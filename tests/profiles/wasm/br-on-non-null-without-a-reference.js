// not yet: v8, spidermonkey, javascriptcore
// `br_on_non_null` whose label takes no reference. By the core specification (Instr_ok/br_on_non_null) the last type of the label is one. The first module is
// (func (block (ref.null any) (br_on_non_null 0))), the second one has `unreachable` in place of the null, and the third one that with (block (result i32) …).
const isValid = (...code) => WebAssembly.validate(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0, 10, code.length + 4, 1, code.length + 2, 0, ...code, 11));
log(isValid(2, 0x40, 0xd0, 0x6e, 0xd6, 0, 11));
log(isValid(2, 0x40, 0, 0xd6, 0, 11));
log(isValid(2, 0x7f, 0, 0xd6, 0, 0, 11, 0x1a));
/* v8, javascriptcore:
true
true
true
spidermonkey:
false
false
true
test262:
throws ReferenceError
*/
