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
  zstd: { create: zlib.createZstdDecompress, options: {}, goOn: C.ZSTD_e_continue, finish: C.ZSTD_e_continue },
};
const ENCODERS = {
  deflate: { create: zlib.createDeflateRaw, whole: zlib.deflateRawSync, finish: C.Z_FINISH },
  zlib: { create: zlib.createDeflate, whole: zlib.deflateSync, finish: C.Z_FINISH },
  gzip: { create: zlib.createGzip, whole: zlib.gzipSync, finish: C.Z_FINISH },
  brotli: { create: zlib.createBrotliCompress, whole: zlib.brotliCompressSync, finish: C.BROTLI_OPERATION_FINISH },
};
ENCODERS["brotli-large"] = ENCODERS.brotli;
ENCODERS.zstd = { create: zlib.createZstdCompress, whole: zlib.zstdCompressSync, finish: C.ZSTD_e_end };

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
  // Zstandard's decoder has another way for a frame that is all there at the first call, with fewer checks: it gets the first
  // byte alone.
  let end = format === "zstd" ? Math.min(1, data.length) : data.length;
  for (;;) {
    const piece = Buffer.allocUnsafe(ROOM);
    stream._handle.writeSync(operation, data, used, end - used, piece, 0, ROOM);
    if (error) break;
    const [left, unused] = stream._writeState;
    used = end - unused;
    pieces.push(piece.subarray(0, ROOM - left));
    if (end < data.length) end = data.length;
    else if (left) break;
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
  stream._handle.onerror = (message) => {
    throw new Error(`${message}, with ${JSON.stringify(options)}`);
  };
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

// How some data end for a decoder, how much of them it uses, how many bytes it takes to see that end, and what comes out.
function decode(format, dictionary, data) {
  const whole = run(format, dictionary, data, "finish");
  if (!whole.error) {
    // Zstandard's decoder does not say whether a frame has ended: when it has, it leaves the next byte alone.
    let isDone = true;
    if (format === "zstd" && whole.used === data.length) {
      const { error, used } = run(format, dictionary, Buffer.concat([data, Buffer.alloc(1)]), "goOn");
      isDone = data.length > 0 && !error && used === data.length;
    }
    return { ...whole, ended: isDone ? "done" : "needsInput", seen: isDone ? whole.used : data.length };
  }
  if (whole.error.code === "Z_BUF_ERROR") {
    return { ...run(format, dictionary, data, "goOn"), ended: "needsInput", seen: data.length };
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
  const name = format.startsWith("brotli") || format === "zstd" ? error.code : error.message;
  return { ended: `error: ${name}`, used: 0, seen: high, output: Buffer.alloc(0) };
}

// How many bytes the frame has that some data begin with, by its headers (RFC 8878 §3.1.1, §3.1.2), if they are all there.
function frameSize(data) {
  if (data.length < 8) return data.length;
  if ((data.readUInt32LE(0) & ~15) === 0x184d2a50) return 8 + data.readUInt32LE(4);
  const descriptor = data[4];
  const isSingle = descriptor >> 5 & 1;
  let at = 5 + (1 - isSingle) + [0, 1, 2, 4][descriptor & 3] + [isSingle, 2, 4, 8][descriptor >> 6];
  for (let isLast = 0; !isLast; ) {
    if (at + 3 > data.length) return data.length;
    const header = data.readUIntLE(at, 3);
    isLast = header & 1;
    at += 3 + ((header >> 1 & 3) === 1 ? 1 : header >> 3);
  }
  return at + 4 * (descriptor >> 2 & 1);
}

// The frames of a file, one after the other. Node's own way goes over what is no frame after the first one.
function decodeFrames(dictionary, data) {
  const pieces = [];
  let at = 0;
  for (;;) {
    const frame = data.subarray(at, at + frameSize(data.subarray(at)));
    const { ended, used, seen, output } = decode("zstd", dictionary, frame);
    pieces.push(output);
    if (ended !== "done" || at + used === data.length) {
      return { ended, used: at + used, seen: at + seen, output: Buffer.concat(pieces) };
    }
    at += used;
  }
}

function decoded(format, dictionary, data, show) {
  if (format.startsWith("zstd") && dictionary) {
    try {
      zlib.createZstdDecompress({ dictionary }).close();
    } catch {
      return { ended: "error: ZSTD_error_dictionary_corrupted", used: 0, seen: 0, size: 0, crc32: 0 };
    }
  }
  const { ended, used, seen, output } =
    format === "zstd-file" ? decodeFrames(dictionary, data) : decode(format, dictionary, data);
  const all = { ended, used, seen, size: output.length, crc32: zlib.crc32(output) };
  return output.length <= show ? { ...all, output: output.toString("hex") } : all;
}

// The same when all of a frame of Zstandard is there at the first call, and nothing says how much of it is used.
function decodedAtOnce(dictionary, data, show) {
  try {
    const output = zlib.zstdDecompressSync(data, dictionary && { dictionary });
    const all = { ended: "done", used: data.length, seen: data.length, size: output.length, crc32: zlib.crc32(output) };
    return output.length <= show ? { ...all, output: output.toString("hex") } : all;
  } catch (error) {
    return { ended: `error: ${error.code}`, used: 0, seen: 0, size: 0, crc32: 0 };
  }
}

const bytes = (digits) => (typeof digits === "string" ? Buffer.from(digits, "hex") : undefined);

function answer({ versions, encode, format, options, flush, dictionary, data, show = -1, atOnce }) {
  if (versions) return process.versions;
  if (encode) {
    const own = format.startsWith("brotli") || format === "zstd"
      ? { params: Object.fromEntries(Object.entries(options).map(([name, value]) => [C[name], value])) }
      : options;
    const all = { ...own, ...(dictionary && { dictionary: bytes(dictionary) }) };
    const encoder = ENCODERS[format];
    const stream = flush ? flushed(encoder, all, bytes(data), flush) : encoder.whole(bytes(data), all);
    return stream.toString("hex");
  }
  return atOnce ? decodedAtOnce(bytes(dictionary), bytes(data), show) : decoded(format, bytes(dictionary), bytes(data), show);
}

require("readline")
  .createInterface({ input: process.stdin })
  .on("line", (line) => process.stdout.write(JSON.stringify(answer(JSON.parse(line))) + "\n"));
