// not yet: v8, spidermonkey, javascriptcore
// Whether a relaxed truncation of a NaN and of numbers out of range gives the same after many calls. The core specification (Relaxed Operations,
// relaxed_trunc) lets an implementation choose between what trunc_sat gives and any number. Whether each call may give another number then is
// open: its notes call that “non-deterministic”, and the editor's answer in WebAssembly/spec #2269 does not. JavaScriptCore gives what trunc_sat
// gives once it has compiled a function. Seen on x86-64 only.
// (module (func (export "s32") (param f32) (result i32) (i32x4.extract_lane 0 (i32x4.relaxed_trunc_f32x4_s (f32x4.splat (local.get 0)))))
//   (func (export "u32") …_f32x4_u …) (func (export "s64") (param f64) …_f64x2_s_zero …) (func (export "u64") (param f64) …_f64x2_u_zero …))
const bytes = `
0061736d01000000010b0260017d017f60017c017f030504000001010719040373333200000375333200010373363400020375363400030a35040c00
2000fd13fd8102fd1b000b0c002000fd13fd8202fd1b000b0c002000fd14fd8302fd1b000b0c002000fd14fd8402fd1b000b`;
// Each number gets a module of its own, whose functions nobody has called before.
const fresh = () => new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(bytes.match(/\w\w/g), (x) => parseInt(x, 16)))).exports;
const hex = (n) => (n >>> 0).toString(16).padStart(8, '0');
for (const name of ['s32', 'u32', 's64', 'u64']) {
  for (const number of [NaN, -1, 2 ** 40]) {
    // The signed ones have a result for -1.
    if (name[0] === 's' && number === -1) continue;
    const exports = fresh();
    const first = exports[name](number);
    let last = first;
    for (let i = 0; i < 1e6 && last === first; i++) last = exports[name](number);
    log(name, number, hex(first), last === first ? 'the same' : `then ${hex(last)}`);
  }
}
/* v8:
"s32" NaN "80000000" "the same"
"s32" 1099511627776 "80000000" "the same"
"u32" NaN "00000000" "the same"
"u32" -1 "00000000" "the same"
"u32" 1099511627776 "ffffffff" "the same"
"s64" NaN "80000000" "the same"
"s64" 1099511627776 "80000000" "the same"
"u64" NaN "00000000" "the same"
"u64" -1 "00000000" "the same"
"u64" 1099511627776 "ffffffff" "the same"
spidermonkey:
"s32" NaN "80000000" "the same"
"s32" 1099511627776 "80000000" "the same"
"u32" NaN "80000000" "the same"
"u32" -1 "ffffffff" "the same"
"u32" 1099511627776 "00000000" "the same"
"s64" NaN "80000000" "the same"
"s64" 1099511627776 "80000000" "the same"
"u64" NaN "00000000" "the same"
"u64" -1 "fffffffe" "the same"
"u64" 1099511627776 "00000000" "the same"
javascriptcore:
"s32" NaN "80000000" "then 00000000"
"s32" 1099511627776 "80000000" "then 7fffffff"
"u32" NaN "80000000" "the same"
"u32" -1 "ffffffff" "the same"
"u32" 1099511627776 "80000000" "the same"
"s64" NaN "80000000" "then 00000000"
"s64" 1099511627776 "80000000" "then 7fffffff"
"u64" NaN "00000000" "the same"
"u64" -1 "00000000" "the same"
"u64" 1099511627776 "00000000" "then ffffffff"
test262:
throws ReferenceError
*/
