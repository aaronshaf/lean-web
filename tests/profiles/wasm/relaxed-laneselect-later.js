// not yet: v8, spidermonkey, javascriptcore
// Whether a relaxed lane selection does the same after many calls. The core specification (Relaxed Operations) lets an implementation choose once:
// “parameters are constant during the execution of any given program”. JavaScriptCore chooses by the bytes of the mask until it has compiled
// a function, and by its bits afterwards. Seen on x86-64 only.
// (module (func (export "i8x16") (param $a i32) (param $b i32) (param $mask i32) (result i32) (i32x4.extract_lane 0
//   (i8x16.relaxed_laneselect (i32x4.splat (local.get $a)) (i32x4.splat (local.get $b)) (i8x16.splat (local.get $mask))))) …)
const bytes = `
0061736d0100000001080160037f7f7f017f03050400000000072104056938783136000005693136783800010569333278340002056936347832
00030a560414002000fd112001fd112002fd0ffd8902fd1b000b14002000fd112001fd112002fd10fd8a02fd1b000b14002000fd112001fd1120
02fd11fd8b02fd1b000b15002000fd112001fd112002adfd12fd8c02fd1b000b`;
const { exports } = new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(bytes.match(/\w\w/g), (x) => parseInt(x, 16))));
const hex = (n) => (n >>> 0).toString(16).padStart(8, '0');
for (const lanes of ['i8x16', 'i16x8', 'i32x4', 'i64x2']) {
  const first = exports[lanes](-1, 0, 0x80);
  let last = first;
  for (let i = 0; i < 1e7 && last === first; i++) last = exports[lanes](-1, 0, 0x80);
  log(lanes, last === first ? 'the same' : `first ${hex(first)} then ${hex(last)}`);
}
/* v8, spidermonkey:
"i8x16" "the same"
"i16x8" "the same"
"i32x4" "the same"
"i64x2" "the same"
javascriptcore:
"i8x16" "first ffffffff then 80808080"
"i16x8" "first 00ff00ff then 00800080"
"i32x4" "first 000000ff then 00000080"
"i64x2" "first 000000ff then 00000080"
test262:
throws ReferenceError
*/
