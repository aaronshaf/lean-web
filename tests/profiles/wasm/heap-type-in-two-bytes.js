// not yet: v8, spidermonkey, javascriptcore
// An abstract heap type written with one byte more than it needs: f0 7f for 70, which is func as a number with a sign. By the core specification
// (Binary Format, Babsheaptype) it is one byte, so only the first module is well-formed; the index of a type is a number, whose encodings can be longer.
// (module (global (ref null func) (ref.null func))), with 70 and with f0 7f in ref.null; the same with the type as f0 7f; and (type 0) as 80 00.
const take = (hex) => WebAssembly.validate(Uint8Array.from(hex.match(/\w\w/g), (x) => parseInt(x, 16)));
log(take('0061736d010000000606017000d0700b'));
log(take('0061736d010000000607017000d0f07f0b'));
log(take('0061736d01000000060701f07f00d0700b'));
log(take('0061736d01000000010401600000060801630000d080000b'));
/* v8, javascriptcore:
true
true
false
true
spidermonkey:
true
false
false
true
test262:
throws ReferenceError
*/
