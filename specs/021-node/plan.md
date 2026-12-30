# Plan: Node (spec 021)

Node's own JavaScript runs as it is, so the work is what it gets from C++: 1,437 things to define (spec 021 FR1), 1,325 without what is refused (DEC-7). They are done in the order in which a program needs them.

## Files

| File | Holds |
|---|---|
| `crates/node-source/` | the reader of Node's C++ (FR24): `token.rs` and `preprocess.rs` the text, `parse.rs` and `ast.rs` its grammar, `source.rs` what the files declare, `types.rs` what a name means, `bindings.rs` what each binding has, `js.rs` what `lib/` asks for, `lean.rs` the generated modules, `units.rs` the units |
| `lean/Node/Gen/` | what it writes: a module for each binding, and `Program.lean`, the program of the notation that they are together |
| `lean/Node/Binding.lean` | how a function of C++ is declared, and what a class of it is |
| `lean/Node/LinkTest.lean` | the bindings beside ECMA-262 |

## In this order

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
