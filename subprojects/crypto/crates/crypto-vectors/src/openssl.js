// Asks OpenSSL, as it is in Node, what `lean-web-crypto` is asked: a line of JSON for a line of JSON, with the same requests and the same answers (spec 006 FR17). What it cannot be
// asked, it says so, `unasked`, and then somebody else has to give that answer.
"use strict";
const crypto = require("crypto");

const hex = (text) => Buffer.from(text, "hex");
const out = (name, bytes) => ({ [name]: bytes.toString("hex") });

// Node's names of the hash functions, by those of the requests.
const hashOf = (name) => name.replace(/^SHA3-/, "sha3-").replace(/^SHA-512\//, "sha512-").replace(/^SHA-/, "sha").toLowerCase();

const aes = (key, mode) => `aes-${8 * key.length}-${mode}`;

function authenticated(cipher, r, size) {
  const [key, iv, aad, text] = [hex(r.key), hex(r.iv), hex(r.aad), hex(r.text)];
  const options = { authTagLength: size, plaintextLength: text.length };
  if (r.decrypt) {
    const own = crypto.createDecipheriv(cipher, key, iv, options);
    own.setAAD(aad, options);
    own.setAuthTag(hex(r.tag));
    return out("text", Buffer.concat([own.update(text), own.final()]));
  }
  const own = crypto.createCipheriv(cipher, key, iv, options);
  own.setAAD(aad, options);
  const sealed = Buffer.concat([own.update(text), own.final()]);
  return { ...out("text", sealed), ...out("tag", own.getAuthTag()) };
}

const OPERATIONS = {
  "aes-gcm": (r) => authenticated(aes(hex(r.key), "gcm"), r, r["tag size"]),
  "chacha20-poly1305": (r) => authenticated("chacha20-poly1305", r, 16),
  digest: (r) => (r.length === undefined ? out("digest", crypto.createHash(hashOf(r.hash)).update(hex(r.message)).digest()) : null),
  hmac: (r) => (r.bits === undefined ? out("mac", crypto.createHmac(hashOf(r.hash), hex(r.key)).update(hex(r.text)).digest()) : null),
};

const lines = require("readline").createInterface({ input: process.stdin });
lines.on("line", (line) => {
  const request = JSON.parse(line);
  let answer;
  if (request.version) answer = { version: process.versions.openssl };
  else if (!Object.hasOwn(OPERATIONS, request.op)) answer = { unasked: `no question about ${request.op}` };
  else {
    try {
      answer = OPERATIONS[request.op](request) ?? { unasked: `not with these fields: ${Object.keys(request).join(", ")}` };
    } catch (why) {
      // What it says is there for whoever reads the file: only that it gives no result is compared.
      answer = { error: why.code ? `${why.code}: ${why.message}` : why.message };
    }
  }
  process.stdout.write(`${JSON.stringify(answer)}\n`);
});
