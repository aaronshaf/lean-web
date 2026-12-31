// HTTP/1.1 as Node has it, its client and its server: a line of JSON for each line of JSON (spec 069 FR21).
//
// `serve` gives a request to Node's server and says what the server has read. `begin` begins with a client that keeps its connections, and `exchange` sends a request with
// it and answers with bytes that whoever asks has made up.

const http = require("http");

function body(message, done) {
  const parts = [];
  message.on("data", (part) => { steps++; parts.push(part); });
  const over = (isWhole) => () => { steps++; done(Buffer.concat(parts).toString("hex"), isWhole); };
  message.on("end", over(true));
  message.on("aborted", over(false));
  message.on("error", () => {});
}

async function serve({ bytes, isLenient }) {
  const events = [];
  const server = http.createServer({ insecureHTTPParser: isLenient, keepAliveTimeout: 0 }, (request, response) => {
    steps++;
    body(request, (content, isWhole) => events.push({
      is: "request", method: request.method, target: hex(request.url), version: request.httpVersion, fields: pairs(request.rawHeaders), content,
      trailers: pairs(request.rawTrailers), isWhole,
    }));
    response.end();
  });
  server.on("connect", (request, _, head) => {
    steps++;
    events.push({
      is: "request", method: request.method, target: hex(request.url), version: request.httpVersion, fields: pairs(request.rawHeaders),
      content: head.toString("hex"), trailers: [], isWhole: true,
    });
  });
  server.on("clientError", (error, socket) => {
    steps++;
    events.push({ is: "failed", why: error.code });
    socket.destroy();
  });
  const end = new End();
  server.emit("connection", end);
  end.push(Buffer.from(bytes, "hex"));
  await settle();
  end.destroy();
  return events;
}

let agent, ends, events;
function begin() {
  agent?.destroy();
  ends = [];
  agent = new http.Agent({ keepAlive: true, maxSockets: 1 });
  agent.createConnection = () => {
    const end = new End();
    ends.push(end);
    return end;
  };
  return {};
}

// `pieces` come one after the other, and `isEnded` says that the server ends the connection behind them.
async function exchange({ method, target, fields, content, parts, isLenient, pieces, isEnded }) {
  events = [];
  const request = http.request({ method, path: target, host: "a.test", headers: fields.flat(), agent, insecureHTTPParser: isLenient, setHost: false });
  request.on("information", ({ statusCode, statusMessage, httpVersion, rawHeaders }) => {
    steps++;
    events.push({ is: "interim", status: statusCode, reason: hex(statusMessage), version: httpVersion, fields: pairs(rawHeaders) });
  });
  const head = (response) => ({
    status: response.statusCode, reason: hex(response.statusMessage), version: response.httpVersion, fields: pairs(response.rawHeaders),
  });
  request.on("response", (response) => {
    steps++;
    // It is told at once, and has its content as that comes.
    const own = { is: "response", ...head(response), content: "", trailers: [], isWhole: false };
    events.push(own);
    response.on("data", (part) => { steps++; own.content += part.toString("hex"); });
    response.on("end", () => { steps++; own.isWhole = true; own.trailers = pairs(response.rawTrailers); });
    response.on("error", () => {});
  });
  for (const name of ["connect", "upgrade"]) {
    request.on(name, (response, socket, rest) => {
      steps++;
      events.push({ is: name, ...head(response), content: rest.toString("hex") });
      socket.destroy();
    });
  }
  request.on("error", (error) => {
    steps++;
    events.push({ is: "failed", why: error.code });
  });
  const before = ends.length;
  // Several writes go out in chunks, when the fields do not say how long the content is.
  if (parts.length > 0) parts.forEach((part) => request.write(part));
  request.end(content === null || parts.length > 0 ? undefined : Buffer.from(content, "hex"));
  await settle();
  const end = ends[ends.length - 1];
  const out = Buffer.concat(end.written).toString("hex");
  end.written = [];
  for (const piece of pieces) {
    if (end.destroyed) break;
    // Bytes for a connection that waits for a request end it: a socket of Node does that by itself (`installFreeSocketDataGuard`).
    if (Object.values(agent.freeSockets).some((free) => free.includes(end))) end.destroy();
    else end.push(Buffer.from(piece, "hex"));
    await new Promise(setImmediate);
  }
  await settle();
  if (isEnded && !end.destroyed) {
    end.push(null);
    await settle();
  }
  const isKept = !end.destroyed;
  if (!isKept) agent.destroy();
  return { out, events, isKept, isNew: ends.length > before };
}

// More bytes for the request of the last `exchange`; the events are what they add.
async function more({ bytes }) {
  const end = ends[ends.length - 1];
  events.length = 0;
  if (!end.destroyed) end.push(Buffer.from(bytes, "hex"));
  await settle();
  return { events, isKept: !end.destroyed };
}

const ASKED = { versions: () => ({ node: process.versions.node, llhttp: process.versions.llhttp }), serve, begin, exchange, more };
