// not yet: v8, spidermonkey, javascriptcore
// How a relaxed lane selection chooses between -1 and 0. By the core specification (Relaxed Operations, irelaxed_laneselect) either each bit of
// the mask chooses for its bit, or the highest bit of the lane's mask for the whole lane. No answer here is a third one: the highest bit
// of each byte for that byte. For 16 bits the core suite has it, “special case for i16x8 to allow pblendvb”. Seen on x86-64 only.
// (module (func (export "i8x16") (param $a i32) (param $b i32) (param $mask i32) (result i32) (i32x4.extract_lane 0
//   (i8x16.relaxed_laneselect (i32x4.splat (local.get $a)) (i32x4.splat (local.get $b)) (i8x16.splat (local.get $mask))))) …)
const bytes = `
0061736d0100000001080160037f7f7f017f03050400000000072104056938783136000005693136783800010569333278340002056936347832
00030a560414002000fd112001fd112002fd0ffd8902fd1b000b14002000fd112001fd112002fd10fd8a02fd1b000b14002000fd112001fd1120
02fd11fd8b02fd1b000b15002000fd112001fd112002adfd12fd8c02fd1b000b`;
const { exports } = new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(bytes.match(/\w\w/g), (x) => parseInt(x, 16))));
const hex = (n) => (n >>> 0).toString(16).padStart(8, '0');
for (const [lanes, ...masks] of [['i8x16', 0x80, 0x7f], ['i16x8', 0x80, 0x8000], ['i32x4', 0x80, 0x80000000], ['i64x2', 0x80, 0x80000000]]) {
  for (const mask of masks) log(lanes, hex(mask), hex(exports[lanes](-1, 0, mask)));
}
/* v8:
"i8x16" "00000080" "ffffffff"
"i8x16" "0000007f" "00000000"
"i16x8" "00000080" "00ff00ff"
"i16x8" "00008000" "ff00ff00"
"i32x4" "00000080" "00000000"
"i32x4" "80000000" "ffffffff"
"i64x2" "00000080" "00000000"
"i64x2" "80000000" "00000000"
spidermonkey, javascriptcore:
"i8x16" "00000080" "ffffffff"
"i8x16" "0000007f" "00000000"
"i16x8" "00000080" "00ff00ff"
"i16x8" "00008000" "ff00ff00"
"i32x4" "00000080" "000000ff"
"i32x4" "80000000" "ff000000"
"i64x2" "00000080" "000000ff"
"i64x2" "80000000" "ff000000"
test262:
throws ReferenceError
*/
