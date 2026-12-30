// not yet: v8, spidermonkey, javascriptcore
// When a function is checked whose body is no code (the opcode ff), or is not valid (a value is left). By the JavaScript interface, “compile a WebAssembly
// module” decodes and validates all of it, so `new WebAssembly.Module` throws a CompileError. The appendix of the core specification on limits lets an
// implementation put off the validation of a function until its first call, which is a trap then, and so a RuntimeError; it does not say so of decoding.
const module = (...body) => Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0, 7, 5, 1, 1, 0x66, 0, 0, 10, body.length + 2, 1, body.length, ...body);
for (const body of [[0, 0xff, 0x0b], [0, 0x41, 0, 0x0b]]) {
  log('validate', WebAssembly.validate(module(...body)));
  let f;
  try {
    f = new WebAssembly.Instance(new WebAssembly.Module(module(...body))).exports.f;
  } catch (e) {
    log('at first', e.name);
    continue;
  }
  for (const call of [1, 2]) {
    try {
      log('call', call, f());
    } catch (e) {
      log('call', call, e.name);
    }
  }
}
/* v8, spidermonkey:
"validate" false
"at first" "CompileError"
"validate" false
"at first" "CompileError"
javascriptcore:
"validate" false
"call" 1 "CompileError"
"call" 2 "CompileError"
"validate" false
"call" 1 "CompileError"
"call" 2 "CompileError"
test262:
throws ReferenceError
*/
