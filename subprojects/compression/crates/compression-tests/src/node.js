// Node's decoders and encoders, a line of JSON for each line of JSON (spec 062 FR5, FR14).
//
// They are asked through what Node's own streams call, because only that says how much of the input was used.
"use strict";
const zlib = require("zlib");
const { Z_NO_FLUSH, Z_FINISH } = zlib.constants;

const DECODERS = { deflate: zlib.createInflateRaw, zlib: zlib.createInflate, gzip: zlib.createGunzip };
const ENCODERS = { deflate: zlib.deflateRawSync, zlib: zlib.deflateSync, gzip: zlib.gzipSync };

const ROOM = 1 << 16;

// Give a decoder all of the data at once: what is wrong with it, what was used of it, and what came out. The window is the
// largest there is, as browsers have it. Node by itself takes the one that the header says, and what a longer distance
// means then depends on where the output is cut into pieces.
function run(format, dictionary, data, flush) {
  const stream = DECODERS[format]({ windowBits: 15, ...(dictionary && { dictionary }) });
  let error = null;
  stream._handle.onerror = (message, _, code) => {
    error = { message, code };
  };
  const pieces = [];
  let used = 0;
  for (;;) {
    const piece = Buffer.allocUnsafe(ROOM);
    stream._handle.writeSync(flush, data, used, data.length - used, piece, 0, ROOM);
    if (error) break;
    const [left, unused] = stream._writeState;
    used = data.length - unused;
    pieces.push(piece.subarray(0, ROOM - left));
    if (left) break;
  }
  stream._handle.close();
  return { error, used, output: Buffer.concat(pieces) };
}

function decode(format, dictionary, data) {
  const ended = (name, { used, output }, seen) => ({
    ended: name, used, seen, size: output.length, crc32: zlib.crc32(output),
  });
  const whole = run(format, dictionary, data, Z_FINISH);
  if (!whole.error) return ended("done", whole, whole.used);
  if (whole.error.code === "Z_BUF_ERROR") {
    return ended("needsInput", run(format, dictionary, data, Z_NO_FLUSH), data.length);
  }
  // The fewest bytes that show the error: it stays one when more follow.
  let low = 0;
  let high = data.length;
  while (low < high) {
    const middle = (low + high) >> 1;
    if (run(format, dictionary, data.subarray(0, middle), Z_NO_FLUSH).error) high = middle;
    else low = middle + 1;
  }
  const { message } = whole.error;
  return { ended: `error: ${message}`, used: 0, seen: high, size: 0, crc32: 0 };
}

const bytes = (digits) => (typeof digits === "string" ? Buffer.from(digits, "hex") : undefined);

function answer({ versions, encode, format, options, dictionary, data }) {
  if (versions) return process.versions;
  if (encode) return ENCODERS[format](bytes(data), { ...options, dictionary: bytes(dictionary) }).toString("hex");
  return decode(format, bytes(dictionary), bytes(data));
}

require("readline")
  .createInterface({ input: process.stdin })
  .on("line", (line) => process.stdout.write(JSON.stringify(answer(JSON.parse(line))) + "\n"));
