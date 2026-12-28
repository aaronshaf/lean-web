// Answers the calculations of crates/numbers as Node does, one result per line. The lines are those
// `lean/Run/Numbers.lean` describes.
'use strict';

const float = new Float64Array(1);
const bits = new BigUint64Array(float.buffer);

const number = (hex) => {
  bits[0] = BigInt('0x' + hex);
  return float[0];
};

// Every NaN is written the same way: which bits a NaN has is not observable in the operations.
const hex = (x) => {
  if (x !== x) return '7ff8000000000000';
  float[0] = x;
  return bits[0].toString(16).padStart(16, '0');
};

// The n, k and s of Number::toString, read back from the String.
const digits = (x) => {
  const [mantissa, exponent] = x.toString().split('e');
  const [whole, fraction = ''] = mantissa.split('.');
  const all = whole + fraction;
  const first = all.search(/[1-9]/);
  const s = all.slice(first).replace(/0+$/, '');
  return `${whole.length - first + Number(exponent ?? 0)} ${s.length} ${s}`;
};

const answers = {
  add: (a, b) => hex(number(a) + number(b)),
  sub: (a, b) => hex(number(a) - number(b)),
  mul: (a, b) => hex(number(a) * number(b)),
  div: (a, b) => hex(number(a) / number(b)),
  lt: (a, b) => String(number(a) < number(b)),
  pow: (a, b) => hex(number(a) ** number(b)),
  round: (d, e) => hex(Number(`${d}e${e}`)),
  digits: (a) => digits(number(a)),
};

const lines = require('node:fs').readFileSync(0, 'utf8').split('\n');
const out = [];
for (const line of lines) {
  if (line === '') continue;
  const [operation, ...operands] = line.split(' ');
  out.push(answers[operation](...operands));
}
process.stdout.write(out.join('\n') + '\n');
