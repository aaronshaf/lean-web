// Runs cases of WebGPU's conformance suite, one for each line of JSON (spec 067 FR15).
//
//   node run.mjs <suite> <source of node>
//
// `{"list": "shader"}` is answered with the names of all cases below that directory of the suite, and `{"case": "<name>"}` with how the case ends: `{"status": "pass"}`, or what the suite
// says, with what it says why, and with `"words": true` in its own words. Before that the case asks for what its shaders do: `{"ask": …}`, which is to be answered with what the Lean program
// says, or with `{"over": true}` when that has no answer. Then nothing is asked any more, and whatever the case says does not count.
import fs from "node:fs";
import path from "node:path";
import * as gpu from "./gpu.mjs";
import { load, loadTypeScript } from "./loader.mjs";
import { ask, readLine, reset, writeLine } from "./ask.mjs";

const [suite, nodeSource] = process.argv.slice(2);
loadTypeScript(nodeSource);
Object.assign(globalThis, gpu);
Object.defineProperty(globalThis, "navigator", { value: { gpu: new gpu.GPU() } });

const source = path.join(suite, "src");
const { Logger } = await load(source, "common/internal/logging/logger.ts");
const { TestQuerySingleCase } = await load(source, "common/internal/query/query.ts");
const { globalTestConfig } = await load(source, "common/framework/test_config.ts");
const { dataCache } = await load(source, "common/framework/data_cache.ts");
// The expected values of most expressions take minutes to work out, and the suite has them in files.
dataCache.setStore({ load: async (name) => new Uint8Array(await fs.promises.readFile(path.join(source, "resources/cache", name))) });
// Every subcase is over before the next one begins, as each question waits for its answer.
globalTestConfig.maxSubcasesInFlight = 1;
globalTestConfig.subcasesBetweenAttemptingGC = Infinity;
// Each case has a device of its own. The suite keeps pipelines with a device, and those of a case before are gone with what the Lean program knew.
globalTestConfig.casesBetweenReplacingDevice = 1;
// Nothing here takes longer than it needs: what stops a question is whoever answers it.
globalTestConfig.noRaceWithRejectOnTimeout = true;

/** The files with tests below a directory of `src/webgpu`. */
function filesBelow(directory) {
  const found = [];
  for (const entry of fs.readdirSync(path.join(source, "webgpu", directory), { withFileTypes: true })) {
    const name = `${directory}/${entry.name}`;
    if (entry.isDirectory()) found.push(...filesBelow(name));
    else if (name.endsWith(".spec.ts")) found.push(name.slice(0, -".spec.ts".length));
  }
  return found.sort();
}

/** The tests of a file. */
const testsOf = async (file) => [...(await load(source, `webgpu/${file}.spec.ts`)).g.iterate()];

/** A case's query, and its name: the file, the test and the parameters, as the suite writes them in an address. */
function named(file, test, { id: { params } }) {
  const query = new TestQuerySingleCase("webgpu", file.split("/"), test.testPath, params);
  const [, files, tests, own] = query.toString().match(/^webgpu:([^:]*):([^:]*):(.*)$/s);
  const directory = `${files},${tests}`.replaceAll(",", "/");
  return { query, name: own === "" ? directory : `${directory}/${own}` };
}

async function list(directory) {
  const all = [];
  for (const file of filesBelow(directory)) {
    for (const test of await testsOf(file)) for (const own of test.iterate(null)) all.push(named(file, test, own).name);
  }
  return all;
}

/** The cases of the tests that were asked for last, for those of one test come behind each other. */
let known = { test: undefined, cases: new Map() };

async function find(name) {
  const found = known.cases.get(name);
  if (found !== undefined) return found;
  // The file is the longest beginning that is one, and the test's name is behind it.
  const parts = name.split("/");
  let length = parts.length - 1;
  while (length > 0 && !fs.existsSync(path.join(source, "webgpu", ...parts.slice(0, length)) + ".spec.ts")) length--;
  const file = parts.slice(0, length).join("/");
  const rest = parts.slice(length).join("/");
  for (const test of await testsOf(file)) {
    const own = test.testPath.join("/");
    if (rest !== own && !rest.startsWith(`${own}/`)) continue;
    const cases = new Map();
    for (const one of test.iterate(null)) {
      const { query, name } = named(file, test, one);
      cases.set(name, { query, one });
    }
    known = { cases };
    if (cases.has(name)) return cases.get(name);
  }
  throw new Error(`no case ${name}`);
}

/** What went wrong, in words that other cases have too: without the shader, its place and the numbers of the case. */
function reason({ name, message }) {
  const kind = name.match(/(EXPECTATION FAILED|VALIDATION FAILED|EXCEPTION|WARN).*$/s)[0];
  const refused = message.match(/^(?:Unexpected compilationInfo 'error' message\.\n(?:.*\n)*?.*?: error: |Unexpected validation error occurred: )(.*)/);
  if (refused !== null) return `refused: ${refused[1]}`;
  if (/^(Missing expected compilationInfo 'error' message|Expected validation error|Validation succeeded unexpectedly)/.test(message)) return "taken, and an error is expected";
  if (/returned: .*\n *expected: /s.test(message)) return "another value";
  if (/^Array had unexpected contents|^Expected value check failed/.test(message)) return "other contents of a buffer";
  if (kind.startsWith("EXCEPTION")) return `${kind}: ${message.split("\n")[0]}`;
  return message.split("\n")[0].replaceAll(/\d+(\.\d+)?/g, "…");
}

/** Why the suite passes over something, without the numbers of the case. */
const passedOver = ({ message }) => (message || "the suite does not say why").replaceAll(/(?<![\w.])-?\d[\d.]*(e[-+]?\d+)?(?!\w)/g, "…");

/** The words of some logs, each with how many have them. */
function counted(logs, words) {
  const all = new Map();
  for (const log of logs) all.set(words(log), (all.get(words(log)) ?? 0) + 1);
  return [...all].map(([what, count]) => (count === 1 ? what : `${count} times ${what}`)).sort();
}

async function run(name, hasWords) {
  const { query, one } = await find(name);
  const once = async () => {
    ask({ ask: "reset" });
    const [recorder, result] = new Logger({ overrideDebugMode: false }).record(name);
    await one.run(recorder, query, []);
    return result;
  };
  let result = await once();
  // Some tests are about a GPU that lacks a language feature, so they run on one.
  const lacks = result.status === "skip" && result.logs?.[0]?.message.match(/^WGSL language feature '(\w+)' is supported$/);
  if (lacks) result = await gpu.without(lacks[1], once);
  const logs = result.logs ?? [];
  const bad = logs.filter((log) => /EXPECTATION FAILED|VALIDATION FAILED|EXCEPTION|WARN/.test(log.name));
  const skipped = logs.filter((log) => log.name.endsWith("SKIP"));
  return {
    status: result.status,
    why: counted(bad, reason),
    skipped: counted(skipped, passedOver),
    ...(hasWords && { words: bad.map(({ name, message, stack }) => `${name}: ${message}\n${stack}`) }),
  };
}

for (let text = readLine(); text !== null; text = readLine()) {
  const request = JSON.parse(text);
  reset();
  writeLine(request.list === undefined ? await run(request.case, request.words) : { cases: await list(request.list) });
}
