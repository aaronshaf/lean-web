// mode: strict
// The text of a bound function is the implementation's own (§20.2.3.5): `function () {`, in SpiderMonkey `function() {`, and in JavaScriptCore with the *"name"* that the function had
// when it was bound.
{
  const text = (f) => Function.prototype.toString.call(f).split('{')[0];
  const plain = (function f() { }).bind(), named = function () { };
  Object.defineProperty(named, 'name', { value: 'a b' });
  log(text(plain), text(plain.bind()), text(named.bind()), text(Map.bind()));
  log(text(Object.getOwnPropertyDescriptor(Map.prototype, 'size').get.bind()));
}
/* v8, test262:
"function () " "function () " "function () " "function () "
"function () "
spidermonkey:
"function() " "function() " "function() " "function() "
"function() "
javascriptcore:
"function f() " "function bound f() " "function a b() " "function Map() "
"function get size() "
*/
