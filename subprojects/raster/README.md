# 2D rasterization, compositing and color

How drawing becomes pixels: path geometry and strokes, coverage, compositing and blending, filters, resampling, and color spaces.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 065](specs/065-raster-and-color/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Raster/` is its library, `Raster`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Raster
cargo xtask full-check --cycle --sub-project raster
```
