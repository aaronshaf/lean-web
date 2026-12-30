// Loads the TypeScript of WebGPU's conformance suite as it is, with the transformer that Node has for its own (its source is `deps/amaro`): Node itself only blanks out types, and the
// suite has enums and parameters that are fields.
import fs from "node:fs";
import { createRequire, registerHooks } from "node:module";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

export function loadTypeScript(nodeSource) {
  const { transformSync } = createRequire(import.meta.url)(path.join(nodeSource, "deps/amaro/dist/index.js"));
  // Of what a file imports, only the values are there when it runs.
  const options = { mode: "transform", transform: { verbatimModuleSyntax: false } };
  registerHooks({
    // The suite names the files that a compiler would make of its own: `./util.js` for `util.ts`.
    resolve(specifier, context, next) {
      if (specifier.startsWith(".") && specifier.endsWith(".js") && context.parentURL) {
        const url = new URL(specifier.replace(/\.js$/, ".ts"), context.parentURL);
        if (fs.existsSync(fileURLToPath(url))) return { url: url.href, format: "module", shortCircuit: true };
      }
      return next(specifier, context);
    },
    load(url, context, next) {
      if (!url.endsWith(".ts")) return next(url, context);
      const filename = fileURLToPath(url);
      const { code } = transformSync(fs.readFileSync(filename, "utf8"), { ...options, filename });
      return { format: "module", source: code, shortCircuit: true };
    },
  });
}

/** Import a file of the suite by its path. */
export const load = (...parts) => import(pathToFileURL(path.join(...parts)).href);
