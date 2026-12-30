'use strict';
// Whether functions of the bindings' classes take any object as their `this`: a line for each, written before the next one is called, since one
// that takes it can end the program. `node --expose-internals --eval '<this>' -- 'tcp_wrap|TCP|value|open' 'udp_wrap|UDP|get|fd'`.
const { writeSync } = require('fs');
const { internalBinding } = require('internal/test/binding');

for (const name of process.argv.slice(1)) {
  const [binding, owner, kind, key] = name.split('|');
  const { prototype } = internalBinding(binding)[owner];
  const isKey = (k) => (typeof k === 'symbol' ? `[${k.description}]` : k) === key;
  const property = Reflect.getOwnPropertyDescriptor(prototype, Reflect.ownKeys(prototype).find(isKey));
  let answer = 'runs';
  try {
    Reflect.apply(property[kind], {}, []);
  } catch (error) {
    if (error instanceof TypeError && error.message === 'Illegal invocation') answer = 'refuses';
  }
  writeSync(1, `${answer}\n`);
}
