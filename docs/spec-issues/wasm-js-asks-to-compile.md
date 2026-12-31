# Who asks whether WebAssembly may be compiled

**Clause**: WebAssembly's proposal for Content Security Policy at its commit of Jun 23 2026 ([`284adaf2`](https://github.com/WebAssembly/content-security-policy/tree/284adaf2fecaf76ac05d35132c09e60bb4145041)), `document/js-api/index.bs`, The WebAssembly Namespace.

**What the text says.** “Perform HostEnsureCanCompileWasmBytes()” is the first step of “compile a WebAssembly module”, and stands once more in `instantiate(bytes, importObject, options)`, before the compilation that asks again.

**The problem.** The published JavaScript Interface has none of this, although Content Security Policy Level 3 says that it has (§4.5). And the steps of the proposal do what no browser does:

- `WebAssembly.validate` compiles with the same steps, so it would throw a `CompileError` where the policy does not let WebAssembly be compiled. The proposal's own overview names `validate` as harmless.
- `instantiate` with bytes would ask twice, and a policy that only reports would get two reports for one call.
- `compile` asks in the part that runs in parallel, where an exception is nobody's: that algorithm looks only for *error*.
- `compileStreaming` and `instantiateStreaming` would ask only after the response was found to be right, so one of another type would be a `TypeError` and no violation.

**A program**, in a page with the policy `script-src 'unsafe-inline'`:

```js
WebAssembly.validate(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0])); // true
WebAssembly.compileStreaming(new Response('no module'));             // rejected with a CompileError
```

**What engines do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, run on Dec 31 2026: `validate` answers. `new Module`, `compile`, `instantiate` with bytes and the two streaming functions fail with a `CompileError`, whatever the bytes and the response are, and `instantiate` with a `Module` goes through. With a policy that only reports, Chromium and Firefox report once for each of these calls. WebKit sends no report, and where the three differ is in [disagreements.md](../disagreements.md#webassembly-javascript-interface).

**What the transcription does** (`corrections.txt` of `wasm-js-api` and `wasm-web-api`, `wasm-js-asks-to-compile`). Each of the five functions asks once, as the first of its steps. The answer without a policy is the default of the proposal: it may be compiled.

**Known elsewhere.** Not searched yet.
