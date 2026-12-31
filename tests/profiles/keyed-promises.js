// Await Dictionary, which SpiderMonkey alone has: `Promise.allKeyed` and `Promise.allSettledKeyed` take an object, and not a list.
const written = (value) => value && typeof value === 'object' ? '{' + Reflect.ownKeys(value).map((key) => String(key) + ':' + written(value[key])).join() + '}' : String(value);
log(['allKeyed', 'allSettledKeyed'].map((name) => typeof Promise[name] + (Promise[name] ? Promise[name].length + Promise[name].name : '')).join());
if (Promise.allKeyed) {
  const cases = {
    some: () => Promise.allKeyed({ a: 1, b: Promise.resolve(2), [Symbol('s')]: 3, 5: 4, 1: 5 }),
    settled: () => Promise.allSettledKeyed({ a: Promise.reject(7), b: 1 }),
    empty: () => Promise.allKeyed({}),
    rejects: () => Promise.allKeyed({ a: Promise.reject(7), b: 1 }),
    'not enumerable': () => Promise.allKeyed(Object.defineProperty({ a: 1 }, 'h', { value: 2 })),
    primitive: () => Promise.allKeyed(1),
    prototype: () => Promise.allKeyed({}).then((result) => Object.getPrototypeOf(result)),
    'asks a proxy': () => { const asked = []; const p = new Proxy({ a: 1 }, new Proxy({}, { get(_, trap) { asked.push(trap); } })); return Promise.allKeyed(p).then(() => asked.join()); },
    'deleted on the way': () => { const o = { get a() { delete o.b; return 1; }, b: 2 }; return Promise.allKeyed(o); },
    'added on the way': () => { const o = { get a() { o.c = 1; return 1; }, b: 2 }; return Promise.allKeyed(o); },
    'a getter throws': () => Promise.allKeyed({ get a() { throw 9; } }),
    'another this': () => Promise.allKeyed.call({}, {}),
  };
  (async () => {
    for (const name in cases) {
      try { log(name, written(await cases[name]())); } catch (error) { log(name, 'throws', error instanceof Error ? error.name : written(error)); }
    }
  })();
}
/* v8, javascriptcore:
"undefined,undefined"
spidermonkey, test262:
"function1allKeyed,function1allSettledKeyed"
"some" "{1:5,5:4,a:1,b:2,Symbol(s):3}"
"settled" "{a:{status:rejected,reason:7},b:{status:fulfilled,value:1}}"
"empty" "{}"
"rejects" "throws" "7"
"not enumerable" "{a:1}"
"primitive" "throws" "TypeError"
"prototype" "null"
"asks a proxy" "ownKeys,getOwnPropertyDescriptor,get"
"deleted on the way" "{a:1}"
"added on the way" "{a:1,b:2}"
"a getter throws" "throws" "9"
"another this" "throws" "TypeError"
*/
