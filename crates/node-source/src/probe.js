'use strict';
// What the bindings of this program have, as JSON: `node --expose-internals --eval '<this>' -- fs util`.
const { internalBinding } = require('internal/test/binding');

const key = (k) => typeof k === 'symbol' ? `[${k.description}]` : k;

function members(object, depth, without = []) {
  const found = [];
  for (const k of Reflect.ownKeys(object)) {
    if (without.includes(k)) continue;
    const d = Reflect.getOwnPropertyDescriptor(object, k);
    const a = `${d.writable ? 'w' : ''}${d.enumerable ? 'e' : ''}${d.configurable ? 'c' : ''}`;
    const what = 'value' in d ? value(d.value, depth) : { t: 'accessor', get: d.get && true, set: d.set && true };
    found.push({ key: key(k), a, ...what });
  }
  return found;
}

function value(v, depth) {
  if (v === null) return { t: 'null' };
  switch (typeof v) {
    case 'number': return { t: 'number', v: Number.isFinite(v) ? v : String(v) };
    case 'bigint': return { t: 'bigint', v: String(v) };
    case 'symbol': return { t: 'symbol', v: v.description };
    case 'undefined': case 'boolean': case 'string': return { t: typeof v, v };
    case 'function': {
      const f = { t: 'function', name: v.name, length: v.length, of: Object.getPrototypeOf(v) === Function.prototype };
      const p = Reflect.getOwnPropertyDescriptor(v, 'prototype');
      if (p !== undefined && depth > 0) {
        f.prototype = members(p.value, depth - 1, ['constructor']);
        f.kept = `${p.writable ? 'w' : ''}${p.enumerable ? 'e' : ''}${p.configurable ? 'c' : ''}`;
        const parent = Object.getPrototypeOf(p.value);
        f.parent = parent === Object.prototype || parent === null ? null : parent.constructor.name;
        f.own = members(v, depth - 1, ['length', 'name', 'prototype', 'arguments', 'caller']);
      }
      return f;
    }
  }
  if (Array.isArray(v)) return { t: 'array', items: v.map((x) => value(x, depth - 1)) };
  const proto = Object.getPrototypeOf(v);
  if ((proto === null || proto === Object.prototype) && depth > 0) return { t: 'object', bare: proto === null, closed: !Object.isExtensible(v), members: members(v, depth - 1) };
  return { t: 'other', class: proto?.constructor?.name };
}

const all = {};
for (const name of process.argv.slice(1)) {
  try {
    const binding = internalBinding(name);
    all[name] = { bare: Object.getPrototypeOf(binding) === null, closed: !Object.isExtensible(binding), members: members(binding, 5) };
  } catch (error) {
    all[name] = { error: String(error) };
  }
}
console.log(JSON.stringify(all));
