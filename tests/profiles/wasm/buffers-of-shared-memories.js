// not yet: v8, spidermonkey, javascriptcore
// The buffers of a shared memory (the WebAssembly threads proposal, JavaScript API, Memories, 3, 6, 8 and 12): they are frozen, growing by no page makes another one, and
// `toFixedLengthBuffer` gives back the object that the memory has, with the length that the memory has then.
const memory = () => new WebAssembly.Memory({ initial: 1, maximum: 3, shared: true });
const fixed = memory();
log(Object.isFrozen(fixed.buffer), Object.isFrozen(fixed.toResizableBuffer()));
const none = memory();
const before = none.buffer;
none.grow(0);
log(before === none.buffer);
const both = memory();
const growable = both.toResizableBuffer();
log(growable.growable, both.toFixedLengthBuffer().growable, growable === both.buffer);
growable.grow(2 * 65536);
log(growable.byteLength, both.buffer.byteLength);
const later = memory();
const old = later.toResizableBuffer();
later.toFixedLengthBuffer();
old.grow(2 * 65536);
log(later.toFixedLengthBuffer().byteLength, later.buffer.byteLength);
/* v8:
true true
false
true false false
131072 131072
131072 131072
spidermonkey:
false false
true
true false false
131072 131072
131072 131072
javascriptcore:
true true
true
true false false
131072 131072
65536 131072
test262:
throws ReferenceError
*/
