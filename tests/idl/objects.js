// What the objects are that Web IDL makes for interfaces, callback interfaces and namespaces (Web IDL §3.7 to §3.14), as a program sees them. A page asks browsers with it (`index.html`), and the suite
// `idl` asks our machine: both run this file, and it takes nothing that only a page has, so that a worker runs it too.
//
// A fact is a pair of strings: a path, `URL.prototype.host`, and what is there, `get "get host"/0, set "set host"/1 ec`.
"use strict";

/** What the global object has of ECMA-262 (§19) and ECMA-402, and what comes after ES2026: no interfaces. */
const ofTheLanguage = new Set(
  (
    "globalThis Infinity NaN undefined eval isFinite isNaN parseFloat parseInt decodeURI decodeURIComponent encodeURI encodeURIComponent escape unescape AggregateError Array ArrayBuffer " +
    "AsyncDisposableStack BigInt BigInt64Array BigUint64Array Boolean DataView Date DisposableStack Error EvalError FinalizationRegistry Float16Array Float32Array Float64Array Function Int8Array " +
    "Int16Array Int32Array Iterator Map Number Object Promise Proxy RangeError ReferenceError RegExp Set SharedArrayBuffer String SuppressedError Symbol SyntaxError TypeError Uint8Array " +
    "Uint8ClampedArray Uint16Array Uint32Array URIError WeakMap WeakRef WeakSet Atomics JSON Math Reflect Temporal Intl"
  ).split(" "),
);

/** What our shell has of its own, for whoever runs a script in it. */
const ofTheShell = new Set(["print", "newRealm", "ShellWindow", "ShellWorker"]);

const isObject = (value) => typeof value === "function" || (typeof value === "object" && value !== null);

const own = (object, key) => Reflect.getOwnPropertyDescriptor(object, key);

/** The names under which the global object has an interface object, a namespace or a function that makes objects: properties that are not enumerable (Web IDL §3.8), as its operations are. */
const names = Object.getOwnPropertyNames(globalThis).filter((name) => {
  const property = own(globalThis, name);
  return !ofTheLanguage.has(name) && !ofTheShell.has(name) && "value" in property && !property.enumerable && isObject(property.value);
});

/** The objects that have a name: `URL`, and `URL.prototype` when it is the one of that interface. */
const known = new Map();
for (const name of [...ofTheLanguage, ...names]) {
  const value = own(globalThis, name)?.value;
  if (!isObject(value) || (known.has(value) && value.name !== name)) continue;
  known.set(value, name);
  const prototype = typeof value === "function" ? own(value, "prototype")?.value : undefined;
  if (isObject(prototype) && own(prototype, "constructor")?.value === value) known.set(prototype, `${name}.prototype`);
}

const nameOf = (object) => (object === null ? "null" : known.get(object) ?? Object.prototype.toString.call(object));

/** An object by its name, a function that has none by its `name` and `length`, and any other value by what it is. */
const shown = (value) => {
  if (isObject(value)) return known.get(value) ?? (typeof value === "function" ? `${JSON.stringify(value.name)}/${value.length}` : nameOf(value));
  return typeof value === "string" ? JSON.stringify(value) : String(value);
};

/** A property: its value, or its getter and setter, and `w`, `e` and `c` for the attributes that are true. */
const described = (property) => {
  const parts = "value" in property ? [shown(property.value)] : [];
  if (property.get) parts.push(`get ${shown(property.get)}`);
  if (property.set) parts.push(`set ${shown(property.set)}`);
  const letters = (property.writable ? "w" : "") + (property.enumerable ? "e" : "") + (property.configurable ? "c" : "");
  return `${parts.join(", ")} ${letters}`.trim();
};

const at = (path, key) => (typeof key === "symbol" ? `${path}[@@${key.description.replace("Symbol.", "")}]` : `${path}.${key}`);

/** What is above an object, and each of its own properties. */
const factsOf = (path, object) => [
  [`${path}'s prototype`, nameOf(Object.getPrototypeOf(object))],
  ...Reflect.ownKeys(object).map((key) => [at(path, key), described(own(object, key))]),
];

/** The facts about what the global object has under a name, with its prototype object; none when it has nothing there. */
const asked = (name) => {
  const property = own(globalThis, name);
  if (property === undefined) return [];
  const facts = [[name, described(property)]];
  const object = property.value;
  // Another name for the same object says nothing of its own.
  if (known.get(object) !== name) return facts;
  facts.push(...factsOf(name, object));
  const prototype = typeof object === "function" ? own(object, "prototype")?.value : undefined;
  if (!isObject(prototype) || known.get(prototype) !== `${name}.prototype`) return facts;
  facts.push(...factsOf(`${name}.prototype`, prototype));
  const hidden = own(prototype, Symbol.unscopables)?.value;
  if (isObject(hidden)) facts.push(...factsOf(at(`${name}.prototype`, Symbol.unscopables), hidden));
  return facts;
};
