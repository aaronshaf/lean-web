// What only programs that nobody wrote use, behind `prelude.js`: the grammar (`grammar.txt`) puts these around what an engine is known to do otherwise. The kept programs of `tests/profiles/` run without it, for they
// show just that, and have names of their own.

// The same with a `get` trap in any case, which answers SpiderMonkey when it asks for `toSource` to write a message (known: to-source-for-a-message).
function proxyWithGet(object, handler) {
  const { get } = handler;
  handler.get = function (target, key) {
    return key === 'toSource' ? () => '' : Reflect.apply(get ?? Reflect.get, this, arguments);
  };
  return proxy(object, handler);
}

// What a `for-in` of a program goes over: an object of its own with the keys that a `for-in` over the value gives. The standard leaves open
// what comes when the loop changes the value or its prototypes (known: for-in-while-the-prototype-changes), in which order a Proxy
// among them is asked (known: for-in-over-a-proxy), and what there is below a TypedArray (known: for-in-below-a-typed-array).
function listed(value) {
  const keys = Object.create(null);
  let object = Object(value), hasView = false;
  while (object !== null && !traces.has(object)) {
    hasView ||= ArrayBuffer.isView(object);
    object = Reflect.getPrototypeOf(object);
  }
  if (object === null) for (const key in value) if (!hasView || Object.hasOwn(value, key)) keys[key] = true;
  return keys;
}

// The same value, but the global object.
function unlessGlobal(value) {
  return value === globalThis ? undefined : value;
}

// The same value, in a place where it is used.
function same(value) {
  return value;
}

// What can stand behind `instanceof`: an object that is no function and inherits from one is none there for JavaScriptCore
// (known: instanceof-with-no-function).
function own(value) {
  return typeof value === 'object' && value !== null && Symbol.hasInstance in value ? Object : value;
}

// What `Object` makes of a value, but for a String: JavaScriptCore lets what inherits from its object write the characters (known: index-of-a-string-below).
function boxed(value) {
  return Object(typeof value === 'string' ? value.length : value);
}

// What a program can write an index into. JavaScriptCore also looks behind the nearest prototype that has the index, for a setter, a Proxy or what is read-only
// (known: index-found-below-another-one): so an object whose prototype has an index, and is not the last one but for a built-in object, is none.
function near(value) {
  const isPlain = (object) => object !== null && !traces.has(object) && !builtIn.has(object);
  const hasIndex = (object) => Reflect.ownKeys(object).some((key) => typeof key === 'string' && String(key >>> 0) === key);
  let object = Object(value);
  if (!isPlain(object)) return value;
  for (object = Reflect.getPrototypeOf(object); isPlain(object); object = Reflect.getPrototypeOf(object)) {
    const behind = Reflect.getPrototypeOf(object);
    if (hasIndex(object) && behind !== null && !builtIn.has(behind)) return [];
  }
  return value;
}

// A list of arguments that no engine refuses by its length alone (known: length-before-the-arguments-are-read): with a Proxy among what it is made of, its length can be another one each time.
function short(value) {
  let object = value;
  while (typeof object === 'object' && object !== null && !traces.has(object)) object = Reflect.getPrototypeOf(object);
  return object === null && !(Reflect.get(Object(value), 'length') > 1000) ? value : typeof value === 'object' && value !== null ? [value] : value;
}

// What V8 can freeze whole: no array that can not be extended already (known: length-of-a-frozen-array).
function extensible(value) {
  return Array.isArray(value) && !Object.isExtensible(value) ? {} : listable(value);
}

// The text of a function that is not written in the program is the implementation's own (known: text-of-a-bound-function, text-of-a-proxy).
var plainBind = Function.prototype.bind, plainText = Function.prototype.toString;
var bound = new WeakSet();
Function.prototype.bind = function bind() {
  const result = Reflect.apply(plainBind, this, arguments);
  bound.add(result);
  return result;
};
Function.prototype.toString = function toString() {
  return bound.has(this) || traces.has(this) ? 'a function' : Reflect.apply(plainText, this, []);
};
