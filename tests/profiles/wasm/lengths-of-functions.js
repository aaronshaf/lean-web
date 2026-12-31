// not yet: v8, spidermonkey, javascriptcore
// How many arguments the functions of WebAssembly need, by their declarations (Web IDL §3.7.1 and §3.7.7): `constructor(Tag exceptionTag, sequence<any> payload, optional
// ExceptionOptions options = {})` two, and `undefined set(any index, optional any value)` one.
const { Exception, Global, Instance, Memory, Module, Table, Tag } = WebAssembly;
log([Module, Instance, Memory, Table, Global, Tag, Exception].map((f) => f.length));
log([Table.prototype.get, Table.prototype.set, Table.prototype.grow, Memory.prototype.grow].map((f) => f.length));
log([Exception.prototype.is, Exception.prototype.getArg, Module.exports, Module.imports, Module.customSections].map((f) => f.length));
/* v8, javascriptcore:
array{ 0: 1 1: 1 2: 1 3: 1 4: 1 5: 1 6: 2 length-e-c: 7 }
array{ 0: 1 1: 1 2: 1 3: 1 length-e-c: 4 }
array{ 0: 1 1: 2 2: 1 3: 1 4: 2 length-e-c: 5 }
spidermonkey:
array{ 0: 1 1: 1 2: 1 3: 1 4: 1 5: 1 6: 1 length-e-c: 7 }
array{ 0: 1 1: 2 2: 1 3: 1 length-e-c: 4 }
array{ 0: 1 1: 2 2: 1 3: 1 4: 2 length-e-c: 5 }
test262:
throws ReferenceError
*/
