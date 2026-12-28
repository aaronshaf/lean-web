// Node's decoders and encoders, a line of JSON for each line of JSON (spec 062 FR5, FR14).
//
// They are asked through what Node's own streams call, because only that says how much of the input was used.
"use strict";
const zlib = require("zlib");
const C = zlib.constants;

// zlib's window is the largest there is, as browsers have it. Node by itself takes the one that the header says, and what a
// longer distance means then depends on where the output is cut into pieces.
const ofZlib = (create) => ({ create, options: { windowBits: 15 }, goOn: C.Z_NO_FLUSH, finish: C.Z_FINISH });
const ofBrotli = (params) => ({
  create: zlib.createBrotliDecompress,
  options: { params },
  goOn: C.BROTLI_OPERATION_PROCESS,
  finish: C.BROTLI_OPERATION_FINISH,
});
const DECODERS = {
  deflate: ofZlib(zlib.createInflateRaw),
  zlib: ofZlib(zlib.createInflate),
  gzip: ofZlib(zlib.createGunzip),
  brotli: ofBrotli({}),
  "brotli-large": ofBrotli({ [C.BROTLI_DECODER_PARAM_LARGE_WINDOW]: 1 }),
};
const ENCODERS = {
  deflate: { create: zlib.createDeflateRaw, whole: zlib.deflateRawSync, finish: C.Z_FINISH },
  zlib: { create: zlib.createDeflate, whole: zlib.deflateSync, finish: C.Z_FINISH },
  gzip: { create: zlib.createGzip, whole: zlib.gzipSync, finish: C.Z_FINISH },
  brotli: { create: zlib.createBrotliCompress, whole: zlib.brotliCompressSync, finish: C.BROTLI_OPERATION_FINISH },
};
ENCODERS["brotli-large"] = ENCODERS.brotli;

const ROOM = 1 << 16;

// Give a decoder all of the data at once: what is wrong with it, what was used of it, and what came out. `flush` is `goOn`
// when more may follow, and `finish` when this is all.
function run(format, dictionary, data, flush) {
  const { create, options, [flush]: operation } = DECODERS[format];
  const stream = create({ ...options, ...(dictionary && { dictionary }) });
  let error = null;
  stream._handle.onerror = (message, _, code) => {
    error = { message, code };
  };
  const pieces = [];
  let used = 0;
  for (;;) {
    const piece = Buffer.allocUnsafe(ROOM);
    stream._handle.writeSync(operation, data, used, data.length - used, piece, 0, ROOM);
    if (error) break;
    const [left, unused] = stream._writeState;
    used = data.length - unused;
    pieces.push(piece.subarray(0, ROOM - left));
    if (left) break;
  }
  stream._handle.close();
  return { error, used, output: Buffer.concat(pieces) };
}

// What an encoder writes when it is told to flush after each third of the data but the last: a constant of zlib's or Brotli's
// says how. Metadata go between the thirds, and are no part of what is decoded.
function flushed({ create, finish }, options, data, flush) {
  const third = Math.ceil(data.length / 3);
  const thirds = [0, 1, 2].map((i) => data.subarray(third * i, third * (i + 1)));
  const isMetadata = flush === "BROTLI_OPERATION_EMIT_METADATA";
  const steps = thirds.slice(0, 2).flatMap((part) =>
    isMetadata
      ? [[part, C.BROTLI_OPERATION_PROCESS], [Buffer.from("metadata"), C[flush]]]
      : [[part, C[flush]]]);
  steps.push([thirds[2], finish]);
  const stream = create(options);
  const pieces = [];
  for (const [part, operation] of steps) {
    for (let used = 0, left = 0; left === 0; ) {
      const piece = Buffer.allocUnsafe(ROOM);
      stream._handle.writeSync(operation, part, used, part.length - used, piece, 0, ROOM);
      left = stream._writeState[0];
      used = part.length - stream._writeState[1];
      pieces.push(piece.subarray(0, ROOM - left));
    }
  }
  stream._handle.close();
  return Buffer.concat(pieces);
}

function decode(format, dictionary, data) {
  const ended = (name, { used, output }, seen) => ({
    ended: name, used, seen, size: output.length, crc32: zlib.crc32(output),
  });
  const whole = run(format, dictionary, data, "finish");
  if (!whole.error) return ended("done", whole, whole.used);
  if (whole.error.code === "Z_BUF_ERROR") {
    return ended("needsInput", run(format, dictionary, data, "goOn"), data.length);
  }
  // The fewest bytes that show the error: it stays one when more follow, but may get another name in Brotli, whose decoder
  // holds commands to the length of their meta-block only when it gives out what it has.
  let error = whole.error;
  let low = 0;
  let high = data.length;
  while (low < high) {
    const middle = (low + high) >> 1;
    const found = run(format, dictionary, data.subarray(0, middle), "goOn").error;
    if (found) [high, error] = [middle, found];
    else low = middle + 1;
  }
  const name = format.startsWith("brotli") ? error.code : error.message;
  return { ended: `error: ${name}`, used: 0, seen: high, size: 0, crc32: 0 };
}

const bytes = (digits) => (typeof digits === "string" ? Buffer.from(digits, "hex") : undefined);

function answer({ versions, encode, format, options, flush, dictionary, data }) {
  if (versions) return process.versions;
  if (encode) {
    const own = format.startsWith("brotli")
      ? { params: Object.fromEntries(Object.entries(options).map(([name, value]) => [C[name], value])) }
      : options;
    const all = { ...own, ...(dictionary && { dictionary: bytes(dictionary) }) };
    const encoder = ENCODERS[format];
    const stream = flush ? flushed(encoder, all, bytes(data), flush) : encoder.whole(bytes(data), all);
    return stream.toString("hex");
  }
  return decode(format, bytes(dictionary), bytes(data));
}

require("readline")
  .createInterface({ input: process.stdin })
  .on("line", (line) => process.stdout.write(JSON.stringify(answer(JSON.parse(line))) + "\n"));
