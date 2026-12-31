// `node -e <this> <port> <certificate> <key>`: takes connections with TLS on a port that it prints, and gives what is in them to the server on the other port.
const [port, certificate, key] = process.argv.slice(1);
const { readFileSync } = require("node:fs");
const net = require("node:net");
const tls = require("node:tls");

const front = tls.createServer({ cert: readFileSync(certificate), key: readFileSync(key) }, (outside) => {
  const inside = net.connect(Number(port), "127.0.0.1");
  // A connection that breaks is the browser's, which asks again or is ended.
  for (const [one, other] of [[outside, inside], [inside, outside]]) one.on("error", () => other.destroy()).pipe(other);
});
front.on("tlsClientError", () => {});
front.listen(0, "127.0.0.1", () => console.log(front.address().port));
// It ends with whoever has started it.
process.stdin.on("end", () => process.exit()).resume();
