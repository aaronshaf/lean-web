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
deriving DecidableEq, Repr

namespace Profile

/-- V8, as Node and Chromium run it. The stack depth is the order of magnitude of its default stack; the
other limits are V8's own. -/
def v8 : Profile where
  limits := { callDepth := 10000, stringLength := 536870888, bigIntBits := 1073741824 }
  annexB := true

/-- SpiderMonkey, as Firefox runs it. -/
def spidermonkey : Profile where
  limits := { callDepth := 10000, stringLength := 1073741822, bigIntBits := 1048576 }
  annexB := true

/-- JavaScriptCore, as WebKit runs it. -/
def javascriptcore : Profile where
  limits := { callDepth := 10000, stringLength := 2147483647, bigIntBits := 1048576 }
  annexB := true

/-- ECMA-262 without its optional parts, for tests that check the core alone (spec 012 FR9). -/
def strictSpec : Profile where
  limits := v8.limits
  annexB := false

end Profile

end EcmaEngine
