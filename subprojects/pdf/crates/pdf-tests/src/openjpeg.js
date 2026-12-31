// OpenJPEG as Firefox has it, a line of JSON for each line of JSON (spec 070 FR7, FR21): `{"components", "data"}` gives `{"samples"}`, eight bits of each
// component next to each other, or `{"wrong"}`. The first argument is the file `openjpeg.wasm` of pdf.js.
//
// What stands here for the program around it is as in pdf.js's own `external/openjpeg/openjpeg.js`, whose exports and imports have names of one letter.
"use strict";
const fs = require("fs");
const module = new WebAssembly.Module(fs.readFileSync(process.argv[1]));

let own, samples, wrong;
const bytes = () => new Uint8Array(own.i.buffer);

function text(place) {
  const all = bytes();
  let end = place;
  while (all[end]) end++;
  return Buffer.from(all.subarray(place, end)).toString();
}

function start() {
  own = new WebAssembly.Instance(module, {
    a: {
      a: (place) => {
        wrong.push(text(place));
      },
      b: (file, vectors, count, written) => {
        const words = new Uint32Array(own.i.buffer);
        let all = 0;
        for (let i = 0; i < count; i++) all += words[(vectors >> 2) + 2 * i + 1];
        words[written >> 2] = all;
        return 0;
      },
      c: (size) => {
        const more = Math.ceil((size - own.i.buffer.byteLength) / 65536);
        try {
          own.i.grow(more);
          return 1;
        } catch {
          return 0;
        }
      },
      d: () => 70,
      e: () => {},
      f: (place, size) => {
        samples = Uint8ClampedArray.from(bytes().subarray(place, place + size));
      },
      g: (place, first, step, count) => {
        const from = new Int32Array(own.i.buffer, place, count);
        for (let i = 0; i < count; i++) samples[first + i * step] = from[i];
      },
      h: (size) => {
        samples = new Uint8ClampedArray(size);
      },
    },
  }).exports;
  own.j();
}

function decode({ components, data }) {
  if (!own) start();
  samples = null;
  wrong = [];
  const input = Buffer.from(data, "hex");
  try {
    const place = own.k(input.length);
    bytes().set(input, place);
    const code = own.m(place, input.length, components, 0, 0, 0, 0);
    own.l(place);
    if (code) return { wrong: wrong.join("; ") || `code ${code}` };
  } catch (error) {
    // What is left of it is worth nothing.
    own = null;
    return { wrong: error.message };
  }
  return samples ? { samples: Buffer.from(samples).toString("hex") } : { wrong: "no picture" };
}

require("readline")
  .createInterface({ input: process.stdin })
  .on("line", (line) => process.stdout.write(JSON.stringify(decode(JSON.parse(line))) + "\n"));
