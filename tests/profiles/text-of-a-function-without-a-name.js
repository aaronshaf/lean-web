// A built-in function without a name: the text is the implementation's (§20.2.3.5). SpiderMonkey has a space before the parentheses for some and none for others, the others always have one.
{
  const text = (f) => typeof f === 'function' ? Function.prototype.toString.call(f).split('{')[0] : typeof f;
  const seen = [];
  new Promise((resolve, reject) => { seen.push(text(resolve), text(reject)); });
  (class extends Promise { constructor(run) { super(run); seen.push(text(run)); } }).resolve(1);
  log('of a promise', seen.join());
  const elements = [];
  const listening = { then(f, g) { elements.push(text(f), text(g)); } };
  for (const name of ['all', 'allSettled', 'any', 'race']) (class extends Promise { static resolve() { return listening; } })[name]([1]);
  log('of the elements', elements.join());
  const after = [];
  (class extends Promise { then(f, g) { after.push(text(f), text(g)); return super.then(f, g); } }).resolve(1).finally(() => 2).then(() => log('of finally', after.join()));
  log('of a revocable proxy', text(Proxy.revocable({}, {}).revoke));
  log('%ThrowTypeError%', text(Object.getOwnPropertyDescriptor((function () { 'use strict'; return arguments; })(), 'callee').get));
  log('Function.prototype', text(Function.prototype));
}
/* v8, javascriptcore, test262:
"of a promise" "function () ,function () ,function () "
"of the elements" "function () ,function () ,function () ,function () ,function () ,function () ,function () ,function () "
"of a revocable proxy" "function () "
"%ThrowTypeError%" "function () "
"Function.prototype" "function () "
"of finally" "function () ,function () ,() => log('of finally', after.join()),undefined,function () ,undefined,function () ,function () "
spidermonkey:
"of a promise" "function () ,function () ,function () "
"of the elements" "function() ,function () ,function() ,function() ,function () ,function() ,function () ,function () "
"of a revocable proxy" "function() "
"%ThrowTypeError%" "function() "
"Function.prototype" "function () "
"of finally" "function() ,function() ,() => log('of finally', after.join()),undefined,function() ,undefined,function () ,function () "
*/
