// PDFium's decoder of JBIG2, as Firefox has it, a line of JSON for each line of JSON (spec 070 FR6, FR21): `{"width", "height", "data"}` gives `{"rows"}`,
// which are the rows that it hands to the viewer, or `{"wrong"}`. The first argument is the file `jbig2.wasm` of pdf.js.
//
// What stands here for the program around it is as in pdf.js's own `external/jbig2/jbig2.js`, whose exports and imports have names of one letter.
"use strict";
const fs = require("fs");
const module = new WebAssembly.Module(fs.readFileSync(process.argv[1]));

let own, rows;
const bytes = () => new Uint8Array(own.i.buffer);

function start() {
  own = new WebAssembly.Instance(module, {
    a: {
      a: () => 0,
      b: (size) => {
        const more = Math.ceil((size - own.i.buffer.byteLength) / 65536);
        try {
          own.i.grow(more);
          return 1;
        } catch {
          return 0;
        }
      },
      c: (code) => {
        throw new Error(`exit ${code}`);
      },
      d: () => {},
      e: () => {
        throw new Error("abort");
      },
      f: (place, stride, offset) => rows.set(bytes().subarray(place, place + stride), offset),
      g: (size) => {
        rows = new Uint8Array(size);
      },
      // Each row has whole words there, and whole bytes here.
      h: (place, stride, wide, height) => {
        rows = new Uint8Array(stride * height);
        for (let y = 0; y < height; y++) rows.set(bytes().subarray(place + y * wide, place + y * wide + stride), y * stride);
      },
    },
  }).exports;
  own.j();
}

function decode({ width, height, data }) {
  if (!own) start();
  rows = null;
  const input = Buffer.from(data, "hex");
  try {
    const place = own.k(input.length);
    bytes().set(input, place);
    own.m(place, input.length, width, height, 0, 0);
    own.l(place);
  } catch (error) {
    // What is left of it is worth nothing.
    own = null;
    return { wrong: error.message };
  }
  return rows ? { rows: Buffer.from(rows).toString("hex") } : { wrong: "no picture" };
}

require("readline")
  .createInterface({ input: process.stdin })
  .on("line", (line) => process.stdout.write(JSON.stringify(decode(JSON.parse(line))) + "\n"));
