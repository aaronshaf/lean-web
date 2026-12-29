# The [[LoadedModules]] of a realm

**Clause**: ES2026 §9.3.1 InitializeHostDefinedRealm; §9.3, Table 19, the row [[LoadedModules]]; §16.2.1.11 FinishLoadingImportedModule, step 1.a.

**What the text says.** A Realm Record has a field with the modules that were imported by code of no script and no module:

> a List of LoadedModuleRequest Records

`import()` in such code names the realm as its _referrer_ (§13.3.10.2, step 2), and when the host has loaded the module, FinishLoadingImportedModule looks into the field:

> a. If _referrer_.[[LoadedModules]] contains a LoadedModuleRequest Record _record_ such that ModuleRequestsEqual(_record_, _moduleRequest_) is *true*, then

**The problem.** InitializeHostDefinedRealm makes the Realm Record and sets every other field, but not this one, and no other step does. So the first such `import()` asks for an element of a List that is not there. A Script Record and a Module Record get an empty List when they are made.

**A program.** The note at HostLoadImportedModule has one for a browser, `<button onclick="import('./foo.mjs')">`: the function of an `onclick` attribute has *null* as its [[ScriptOrModule]]. A script needs a function that is made while no script is active. The timeout of an `Atomics.waitAsync` settles its promise then:

```js
const view = new Int32Array(new SharedArrayBuffer(4));
const make = Reflect.apply.bind(null, Function, null, ["return import('./there.js')"]);
const call = Function.prototype.call.bind(Function.prototype.call);
const load = () => Atomics.waitAsync(view, 0, 0, 1).value.then(make).then(call);
load().then((m) => load().then((n) => print(m === n)));
```

A `setTimeout` of a script is no such case: its callback is a function of the script. Neither is `Promise.resolve(text).then(Function)`: the script that was active when a promise job was enqueued has to be active again when it runs (§9.5.5). Our host for test262 does not see to that yet, so there `strict-spec` stops for that program as well.

**What the transcription does.** The transcription has the steps as they are, and with the `strict-spec` profile the run stops there. For the other profiles the generated Lean sets the field to an empty List, with the step that the draft has (`corrections.txt`, `loaded-modules-of-a-realm`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three load the module, and give the same one the second time: Chromium 159.0.8154.112 (V8), Firefox 162.0.2 and WebKit 2413 ran a page with an `onclick`, an `onerror` and a `setTimeout`. So did the shell of SpiderMonkey 162.0.2 with `Promise.resolve(text).then(Function)` and the whole path; it ends before the timeout of the program above. Node 26.15.1 on a file and the shell of JavaScriptCore 331672 refuse an `import()` without a script whatever its module is: Node has no callback there that loads modules, and the shell no path to start from. That is the part of their hosts, and says nothing about the realm.

**Known elsewhere.** The draft on the web, as we read it on Dec 29 2026, has the step: “Set _realm_.[[LoadedModules]] to a new empty List.” We searched for the pull request that added it and did not find it.
