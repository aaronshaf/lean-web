# Run

The command-line entry points of the Lean side: the runner and the checker (`Check/`), and the realm with the web's interfaces (`Interfaces.lean`).

## Use it from Lean

**Run a script in a realm with the interfaces of the web.** `Run.Interfaces.ready` links the programs of ECMA-262 and of the web standards that are written, with what these declare in IDL. A realm has a global object
of an interface that they declare, and no page: no document, no event loop, no network.

```lean
import Run.Interfaces

open Run.Interfaces

/-- What a script prints in a new realm, and the error that ends it, if one does. -/
def runs (global : String) (script : String) : String := match ready with
  | .error why => why
  | .ok R => match runScripts R global [script] with
    | (printed, none) => "\n".intercalate printed
    | (printed, some why) => "\n".intercalate (printed ++ [why])

#eval IO.println (runs "Window" "print(new URL('../b?c#d', 'https://example.com/a/').href); print(new TextEncoder().encode('é').length)")
-- https://example.com/b?c#d
-- 2
#eval IO.println (runs "DedicatedWorkerGlobalScope" "print(typeof URL, typeof SVGPoint); URL('a:b')")
-- function
-- throws TypeError: 
```

**What a name has by the texts:** `namesUnder` gives the members that the IDL declares under a name, those of mixins and partial interfaces among them.

```lean
import Run.Interfaces

open Run.Interfaces

/-- The members of an interface, a callback interface or a namespace, by the texts that are here. -/
def members (name : String) : List String := match ready with
  | .error why => [why]
  | .ok R => ((namesUnder R.source.declared.all (textOfString name)).getD []).map fun one => String.ofList (one.map Char.ofNat)

#eval members "URLSearchParams"
-- ["size", "append", "delete", "get", "getAll", "has", "set", "sort", "entries", "forEach", "keys", "values"]
```

**From the command line:** `lake build lean-web-idl`, and then `.lake/build/bin/lean-web-idl Window script.js` runs a script file; `shell` in place of `Window` is a global object of our own, with the interfaces that are
exposed everywhere (`[Exposed=*]`). The suite `idl` asks the same program (`cargo xtask conformance idl`), and [tests/idl](../../tests/idl/README.md) has what three browsers answer.

**Not there yet:** a page, whose realm HTML's algorithms make, and every interface that no text here declares yet. A step that needs something of these stops the run with its name.
