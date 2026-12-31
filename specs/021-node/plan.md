# Plan: Node (spec 021)

Node's own JavaScript runs as it is, so the work is what it gets from C++: 1,437 members of its bindings (spec 021 FR1), 1,325 without what is refused (DEC-7), and behind them the functions at 10,475 places that a program can come to (DEC-8). A member is its function in C++, and each function becomes Lean from clang's tree of it (FR25), a library or a part of `src/` at a time, whole files and never the one function that is needed next.

## Files

| File | Holds |
|---|---|
| `crates/node-source/` | the reader of Node's C++ (FR24): `token.rs` and `preprocess.rs` the text, `parse.rs` and `ast.rs` its grammar, `source.rs` what the files declare, `types.rs` what a name means, `bindings.rs` what each binding has, `js.rs` what `lib/` asks for, `lean.rs` the generated modules, `units.rs` the units, `functions.rs` which functions a program reaches |
| `crates/node-source/src/tree/` | C and C++ as Lean functions (FR25): `json.rs` clang's tree, `program.rs` what a name in it means, `expr.rs`, `object.rs` and `body.rs` what an expression, an object and a statement become, `pieces.rs` loops and long branches as functions of their own, `lower.rs` the classes with their sizes and places, `lean.rs` the modules; `calls.rs`, `runtime.rs` and `search.rs` the comparison with the compiled library |
| `lean/Node/Cpp/` | what that Lean stands on: `Memory.lean` the bytes, `Number.lean` the numbers of C on x86-64, `Library.lean` what C's library does, `Calls.lean` the calls of the comparison |
| `lean/Node/Gen/` | what it writes: a module for each binding, and `Program.lean`, the program of the notation that they are together; a folder for each library, with a module for each file of its C |
| `lean/Node/Binding.lean` | how a function of C++ is declared, and what a class of it is |
| `lean/Node/LinkTest.lean` | the bindings beside ECMA-262 |

## The C and C++, in this order

| Step | Files | Places that a program reaches |
|---|---|---|
| 1. llhttp and nghttp2 | 29 | 628 |
| 2. c-ares, HdrHistogram, merve, nbytes, uvwasi | 103 | 1,018 |
| 3. `src/`, ncrypto and the headers of V8, Abseil, ada and simdjson that they use | 146 | 8,234 |
| 4. libuv | 35 | 593 |
| 5. OpenSSL, as the release builds it without assembly | some 900 | counted when its source is pinned |

What a function gets from elsewhere is a parameter of it (`Outside`), so a library stands by itself before Linux, V8 or another library is there. What is written by hand then fills these in: V8's API over ECMA-262, the calls of Linux over the kernel of `lean/Host`, and the libraries of C and C++ that have no source here.

## The members of the bindings, in this order

| Step | Units | What works after it |
|---|---|---|
| 1. The list, with every function declared | 67 lists of constants | nothing runs yet, and everything that is missing has a name |
| 2. The start: `internal/per_context/*`, `internal/bootstrap/{realm,node}`, the switches, `internal/main/run_main_module` | what these ask for of `util`, `errors`, `config`, `symbols`, `types`, `builtins`, `module_wrap`, `async_wrap`, `task_queue`, `timers`, `trace_events`, `process_methods`, `credentials`, `options`, `url`, `modules`, `contextify`, and `process` | `lean-web-run --host node script.js` with `require('path')` and `require('events')` |
| 3. What nearly every program uses: the rest of these, `buffer`, `string_decoder`, `encoding_binding`, `uv`, `os`, `constants` | about 330 | `util`, `assert`, `Buffer`, `url`, timers, promises, `console.log` |
| 4. Files: `fs`, `fs_dir`, `fs_event_wrap`, `permission`, `stream_wrap`, `pipe_wrap`, `tty_wrap` on the virtual file system | about 150 | `fs`, streams of files, ES modules from files |
| 5. The network and processes: `tcp_wrap`, `udp_wrap`, `cares_wrap`, `http_parser`, `process_wrap`, `spawn_sync`, `signal_wrap`, `js_stream`, `stream_pipe`, `messaging`, `worker`, `locks`, `blob`, `block_list` | about 190 | `net`, `http`, `child_process`, workers |
| 6. What has a library of its own: `crypto`, `tls_wrap`, `http2`, `zlib`, `icu`, `wasi`, `wasm_web_api`, `url_pattern` | about 440 | `crypto`, `https`, `zlib`, WASI |
| 7. The rest: `performance`, `v8`, `heap_utils`, `watchdog`, `webstorage`, `serdes`, `ipc_serdes`, `diagnostics_channel`, `cjs_lexer`, `sqlite` once spec 060 DEC-6 has it | about 230 | every built-in module |

Node's own tests (`test/parallel` and the others of FR11) measure each step from the second one on.

## Speed

Reading all of `lib/` takes minutes and starting takes most of a minute, before the first line of a program (spec 021 DEC-6), so a run begins from a start that is kept: made when the project is built, by the same machine and the same parser, in a file whose name has the hash of all that it is made from, and made again and compared in the cycle.
