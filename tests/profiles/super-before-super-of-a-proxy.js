// not yet: javascriptcore
// `super.a` asks for *this* first, and before `super()` has returned that is a ReferenceError (§13.3.7.1, §9.1.1.3.3). JavaScriptCore throws a TypeError when the class extends a Proxy.
const thrown = (parent) => {
  class A extends parent { constructor() { super(super.a); } }
  try { new A(); } catch (error) { return error.name; }
};
class B { }
log(thrown(B), thrown(new Proxy(B, {})), thrown(new Proxy(new Proxy(B, {}), {})));
/* v8, spidermonkey, test262:
"ReferenceError" "ReferenceError" "ReferenceError"
javascriptcore:
"ReferenceError" "TypeError" "TypeError"
*/
