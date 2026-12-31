// not yet: v8, spidermonkey, javascriptcore
// The order of the properties of the namespace object, without those that a browser or a proposal adds. Web IDL §3.13 defines the operations first and then the interfaces, and
// the errors come after all of them (WebAssembly JavaScript Interface §5.10).
const of = ["compile", "validate", "instantiate", "JSTag", "Module", "Instance", "Memory", "Table", "Global", "Tag", "Exception", "CompileError", "LinkError", "RuntimeError"];
log(Reflect.ownKeys(WebAssembly).filter((key) => of.includes(key)).join());
log("toSource" in WebAssembly && Object.hasOwn(WebAssembly, "toSource"));
/* v8:
"compile,validate,instantiate,Module,Instance,Table,Memory,Global,Tag,JSTag,Exception,CompileError,LinkError,RuntimeError"
false
spidermonkey:
"compile,instantiate,validate,Module,Instance,Memory,Table,Global,CompileError,LinkError,RuntimeError,Tag,Exception,JSTag"
true
javascriptcore:
"CompileError,Exception,Global,Instance,LinkError,Memory,Module,RuntimeError,Table,Tag,compile,instantiate,validate,JSTag"
false
test262:
throws ReferenceError
*/
