// not yet: v8, javascriptcore
// The Error Stack Accessor, which SpiderMonkey alone has, and does not follow in all: its getter gives a String for what is no error, and its setter takes any value. In V8 and
// JavaScriptCore each error has a property of its own, and the semantics has none of these yet; nor does it have what the String says.
const own = Object.getOwnPropertyDescriptor(new Error('a'), 'stack');
log(own ? ('value' in own ? 'data' : 'accessor') : 'none', own ? own.enumerable + ' ' + own.configurable : '');
const accessor = Object.getOwnPropertyDescriptor(Error.prototype, 'stack');
log(accessor ? accessor.get.name + accessor.get.length + ' ' + accessor.set.name + accessor.set.length + ' ' + accessor.enumerable + ' ' + accessor.configurable : 'none');
const attempt = (action) => { try { return action(); } catch (error) { return error.name; } };
if (accessor) {
  const { get, set } = accessor;
  log([new Error('a'), new TypeError(), {}, Error.prototype, Object.create(new Error()), 1, undefined].map((value) => attempt(() => typeof get.call(value))).join());
  const after = (value, object = {}) => attempt(() => { set.call(object, value); const p = Object.getOwnPropertyDescriptor(object, 'stack'); return typeof p.value + ' ' + p.writable + p.enumerable + p.configurable; });
  log(after('x'), '|', after(1), '|', after(undefined), '|', attempt(() => set.call({})), '|', attempt(() => set.call(1, 'x')));
  log(after('x', Object.preventExtensions({})), '|', after('x', Object.defineProperty({}, 'stack', { value: 1 })), '|', after('x', Object.defineProperty({}, 'stack', { value: 1, configurable: true })));
  const instance = new Error('a');
  instance.stack = 'x';
  log(instance.stack, delete instance.stack, typeof instance.stack);
  log(attempt(() => { set.call(Error.prototype, 'x'); return 'value' in Object.getOwnPropertyDescriptor(Error.prototype, 'stack'); }));
}
/* v8:
"accessor" "false true"
"none"
spidermonkey:
"none" ""
"get stack0 set stack1 false true"
"string,string,string,string,string,TypeError,TypeError"
"string truetruetrue" "|" "number truetruetrue" "|" "undefined truetruetrue" "|" "TypeError" "|" "TypeError"
"TypeError" "|" "TypeError" "|" "string truetruetrue"
"x" true "string"
true
javascriptcore:
"data" "false true"
"none"
test262:
"none" ""
"get stack0 set stack1 false true"
"string,string,undefined,undefined,undefined,TypeError,TypeError"
"string truetruetrue" "|" "TypeError" "|" "TypeError" "|" "TypeError" "|" "TypeError"
"TypeError" "|" "TypeError" "|" "TypeError"
"x" true "string"
"TypeError"
*/
