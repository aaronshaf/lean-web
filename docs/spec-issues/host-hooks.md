# Host hooks that return no completion, and one that is not in the list

**Clause**: ES2026 §4.2 Hosts and Implementations, §7.3.29 HostEnsureCanAddPrivateElement and Annex D.1 Host Hooks.

**What the text says.** §4.2 defines a host hook, and asks two things of each:

> A host hook is an abstract operation that is defined in whole or in part by an external source. All host hooks must be listed in Annex D. A host hook must conform to at least the following requirements:
>
> - It must return either a normal completion or a throw completion.

**The problem.** The rest of the text does neither.

- Only five of the sixteen host hooks are declared to return a completion: HostEnsureCanAddPrivateElement (§7.3.29), HostCallJobCallback (§9.5.3), HostEnsureCanCompileStrings (§19.2.1.2), HostResizeArrayBuffer (§25.1.3.8) and HostGrowSharedArrayBuffer (§25.2.2.4). The other eleven return a value that is none, by their headings: a JobCallback Record (HostMakeJobCallback), ~unused~ (HostEnqueuePromiseJob and six more), a List (HostGetImportMetaProperties, HostGetSupportedImportAttributes), a Boolean (HostHasSourceTextAvailable). The steps that call them take the value as it is, without `?`.
- Annex D.1 has fifteen of them, and InitializeHostDefinedRealm, whose steps the text has itself. HostEnsureCanAddPrivateElement is not in it.

So the two sentences are true of the hooks that can fail, and no program can tell that the others don't return a Completion Record.

**A program.** A hook that can't fail, HostMakeJobCallback, gives its callback back, and one that can, HostEnsureCanCompileStrings, lets a program make code in a host that has nothing against it:

```js
Promise.resolve(1).then((v) => print("job", v));
print(new Function("return 2")());
```

**What the transcription does.** Each hook returns what its heading says. All sixteen are hooks of ours, with the number of parameters that the text gives them (`Host.Hooks`, `Host.TypesTest.hooks_cover_spec`), HostEnsureCanAddPrivateElement too.

**What engines do.** All three print `2`, then `job 1`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** We searched the issues and pull requests of tc39/ecma262 by keyword and found nothing about either sentence. The draft of Dec 23 2026 has both. It has a seventeenth host hook, HostGetCodeForEval, which returns no completion either and is in the list; the rest is the same.
