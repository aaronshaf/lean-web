// not yet: v8, spidermonkey, javascriptcore
// The attribute of a tag, which is always 0, written as a number of two bytes. By the core specification (Binary Format, Btagtype) it is the byte
// 0x00 and no number, so the second module is malformed. (module (tag)), and the same with 80 00 for 00.
const take = (hex) => WebAssembly.validate(Uint8Array.from(hex.match(/\w\w/g), (x) => parseInt(x, 16)));
log(take('0061736d010000000104016000000d03010000'));
log(take('0061736d010000000104016000000d0401800000'));
/* v8, spidermonkey:
true
true
javascriptcore:
true
false
test262:
throws ReferenceError
*/
