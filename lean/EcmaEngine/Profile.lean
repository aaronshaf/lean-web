import Ecma.Ops

/-!
# Profiles

A profile is one implementation's answers where ECMA-262 leaves the choice to implementations (spec 012
FR8). `docs/open-points.md` lists every such place with each engine's answer; a field here is an answer
that something in the semantics reads.
-/

namespace EcmaEngine

open Ecma

/-- One engine family's answers. -/
structure Profile where
  /-- The limits of the implementation (spec 011 FR8). -/
  limits : Limits
  /-- Whether Annex B is on (spec 012 FR9). -/
  annexB : Bool
  /-- What stands after `()` in the source text of a function that has none of its own (§20.2.3.5). -/
  nativeCode : Utf16
deriving DecidableEq, Repr

namespace Profile

/-- The `NativeFunction` syntax on three lines, as SpiderMonkey and JavaScriptCore write it. -/
def nativeCodeOnItsLine : Utf16 := u%" {\n    [native code]\n}"

/-- V8, as Node and Chromium run it. The stack depth is the order of magnitude of its default stack; the
other limits are V8's own. Proper tail calls are ECMA-262's (§15.10.3), which V8 does not have: leaving them out would
be a difference from the standard, which DIFFERENCES.md does not have. -/
def v8 : Profile where
  limits := { callDepth := 10000, tailCalls := true, stringLength := 536870888, bigIntBits := 1073741824 }
  annexB := true
  nativeCode := u%" { [native code] }"

/-- SpiderMonkey, as Firefox runs it, but with proper tail calls, as `v8`. -/
def spidermonkey : Profile where
  limits := { callDepth := 10000, tailCalls := true, stringLength := 1073741822, bigIntBits := 1048576 }
  annexB := true
  nativeCode := nativeCodeOnItsLine

/-- JavaScriptCore, as WebKit runs it. -/
def javascriptcore : Profile where
  limits := { callDepth := 10000, tailCalls := true, stringLength := 2147483647, bigIntBits := 1048576 }
  annexB := true
  nativeCode := nativeCodeOnItsLine

/-- ECMA-262 without its optional parts, for tests that check the core alone (spec 012 FR9). -/
def strictSpec : Profile where
  limits := v8.limits
  annexB := false
  nativeCode := v8.nativeCode

end Profile

end EcmaEngine
