# Network protocols

The network below Fetch: the bytes that a browser sends, and how it reads what comes back. HTTP/1.1, 2 and 3, QUIC, TLS, DNS, WebSocket, the transports of WebRTC, and cookies.

**There is no code here yet.** How to use it from Lean will stand here with its first code.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 069](specs/069-network-protocols/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Net/` is its library, `Net`. It may import `Compression` and `Crypto`, and Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Net
cargo xtask full-check --cycle --sub-project net
```
