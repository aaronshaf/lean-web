// An engine as a runner of spec 004 FR18: it reads one JSON request per line and writes one JSON answer per line,
// as `lean-web-run --batch` does. It runs in Node, and in the shells of SpiderMonkey and JavaScriptCore. Each
// request gets a realm of its own, in which its preludes and its test run as scripts, each followed by the promise
// jobs it left.
'use strict';

// Behind the step budget, which only the semantics counts.
const TIMEOUT = 5000;

// The text of the global object is up to the host, and in the shells it says what Node's says. A program that goes over
// the properties of an error's constructor does not see what an engine adds to `Error`.
const plain = (global) => {
  Object.defineProperty(global, Symbol.toStringTag, { value: 'Object', configurable: true });
  for (const name of ['stackTraceLimit', 'captureStackTrace']) {
    Object.defineProperty(global.Error, name, { enumerable: false });
  }
  return global;
};

// What each of them has for it: a realm in which `print` is the given function, whether a text is a script, running
// one, running the promise jobs, reading a file, and answering every line of the input.
const node = () => {
  const [fs, readline, vm] = ['fs', 'readline', 'vm'].map((name) => require(`node:${name}`));
  // What a program leaves rejected is its own business.
  process.on('unhandledRejection', () => {});
  return {
    // Its promise jobs run at the end of each script.
    realm: () => plain(vm.createContext(vm.constants.DONT_CONTEXTIFY, { microtaskMode: 'afterEvaluate' })),
    check: (source) => void new vm.Script(source),
    checkModule: (source) => void new vm.SourceTextModule(source),
    // Without `displayErrors: false` it reads `stack` of what is thrown, which a program can see.
    run: (realm, source) =>
      void new vm.Script(source).runInContext(realm, { timeout: TIMEOUT, displayErrors: false }),
    finish: () => {},
    isTimeout: (error) => error?.code === 'ERR_SCRIPT_EXECUTION_TIMEOUT',
    read: (file) => fs.readFileSync(file, 'utf8'),
    serve: (answer) => {
      const lines = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
      lines.on('line', (line) => process.stdout.write(`${answer(line)}\n`));
    },
  };
};

const shell = (engine) => {
  const { print, readline } = globalThis;
  return {
    isTimeout: () => false,
    serve: (answer) => {
      // At the end of the input one of them says `null`, and the other goes on with empty lines.
      for (let line = readline(); line; line = readline()) print(answer(line));
    },
    ...engine,
  };
};

const spidermonkey = ({ compileToStencil, drainJobQueue, newGlobal, os } = globalThis) =>
  shell({
    realm: () => plain(newGlobal()),
    check: (source) => void compileToStencil(source),
    checkModule: (source) => void compileToStencil(source, { module: true }),
    run: (realm, source) => void realm.evaluate(source),
    finish: () => drainJobQueue(),
    read: (file) => os.file.readFile(file),
  });

const javascriptcore = ({ $, checkModuleSyntax, checkScriptSyntax, drainMicrotasks, readFile } = globalThis) => {
  const realms = new WeakMap();
  // What these throw is a string.
  const syntax = (check, source) => {
    try {
      check(source);
    } catch (error) {
      throw new SyntaxError(String(error));
    }
  };
  return shell({
    realm: () => {
      const realm = $.createRealm();
      realms.set(realm.global, realm);
      return plain(realm.global);
    },
    check: (source) => syntax(checkScriptSyntax, source),
    checkModule: (source) => syntax(checkModuleSyntax, source),
    run: (realm, source) => void realms.get(realm).evalScript(source),
    finish: () => drainMicrotasks(),
    read: (file) => readFile(file),
  });
};

const engine =
  typeof process === 'object' ? node() : typeof newGlobal === 'function' ? spidermonkey() : javascriptcore();

// The name of the error's constructor, and its message; what is no error has no name.
const show = (error) => {
  const isObject = (typeof error === 'object' && error !== null) || typeof error === 'function';
  if (!isObject) return { name: '', message: String(error) };
  try {
    return { name: String(error.constructor.name), message: String(error.message) };
  } catch {
    return { name: '', message: 'an object that does not say what it is' };
  }
};

const answer = ({ test, mode, preludes, steps, parse }) => {
  const printed = [];
  const ended = (completion, file, error = null) =>
    ({ completion, in: file, error, printed: printed.slice(), async: null, steps: 0 });
  // One step is not enough for anything.
  if (steps <= 1) return ended('out-of-steps', null);
  if (parse) {
    const source = (mode === 'strict' ? '"use strict";\n' : '') + engine.read(test);
    try {
      (mode === 'module' ? engine.checkModule : engine.check)(source);
    } catch (error) {
      return ended('parse-error', null, show(error));
    }
    return ended('normal', null);
  }
  if (mode === 'module') return ended('unsupported', null, { name: 'unsupported', message: 'modules' });
  const realm = engine.realm();
  Object.defineProperty(realm, 'print', { value: (text) => void printed.push(text), configurable: true });
  engine.run(realm, PRINT);
  for (const file of [...preludes, test]) {
    const place = file === test ? null : file;
    const source = (file === test && mode === 'strict' ? '"use strict";\n' : '') + engine.read(file);
    try {
      engine.check(source);
    } catch (error) {
      return ended('parse-error', place, show(error));
    }
    try {
      engine.run(realm, source);
    } catch (error) {
      // A script that throws is the end: the jobs it left, and what looking at the error runs, are not part of what
      // the program did. The jobs run all the same, so that the next program does not have them.
      const result = ended('throw', place);
      engine.finish();
      return engine.isTimeout(error) ? { ...result, completion: 'out-of-steps' } : { ...result, error: show(error) };
    }
    engine.finish();
  }
  const result = ended('normal', null);
  if (printed.some((line) => line.startsWith('Test262:AsyncTestFailure:'))) result.async = 'failed';
  else if (printed.includes('Test262:AsyncTestComplete')) result.async = 'done';
  return result;
};

// `print` is a function of the realm that uses it, for that is where a promise job runs it.
const PRINT = `Object.defineProperty(globalThis, 'print', {
  value: ((write) => ({ print(value) { write(\`\${value}\`); } }).print)(print),
  writable: true, enumerable: false, configurable: true,
})`;

// Half a surrogate pair has no place in UTF-8.
const wellFormed = (_, value) => (typeof value === 'string' ? value.toWellFormed() : value);

engine.serve((line) => JSON.stringify(answer(JSON.parse(line)), wellFormed));
