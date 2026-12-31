// What the scripts for Node share: a connection without a network, and a line of JSON for each line of JSON. A script stands behind it and says what can be asked, `ASKED`.
"use strict";
const { Duplex } = require("stream");

const hex = (text) => Buffer.from(text, "latin1").toString("hex");
const pairs = (raw) => Array.from({ length: raw.length / 2 }, (_, i) => [hex(raw[2 * i]), hex(raw[2 * i + 1])]);

let steps = 0;
// Until nothing happens any more: all of it is in this process.
async function settle() {
  for (let quiet = 0; quiet < 4; quiet++) {
    const before = steps;
    await new Promise(setImmediate);
    if (steps !== before) quiet = -1;
  }
}

// One end of a connection: what is written into it is kept, and what comes is pushed.
class End extends Duplex {
  constructor() {
    super({ allowHalfOpen: false });
    this.written = [];
  }
  _read() {}
  _write(chunk, _, done) {
    steps++;
    this.written.push(chunk);
    done();
  }
  // What a socket of Node has beside that.
  destroySoon() {
    if (this.writable) this.end();
    if (this.writableFinished) this.destroy();
    else this.once("finish", this.destroy);
  }
  setTimeout() { return this; }
  setKeepAlive() { return this; }
  setNoDelay() { return this; }
  ref() { return this; }
  unref() { return this; }
}

(async () => {
  for await (const line of require("readline").createInterface({ input: process.stdin })) {
    if (!line) continue;
    const request = JSON.parse(line);
    process.stdout.write(JSON.stringify(await ASKED[request.ask](request)) + "\n");
  }
})();
