import Run.Later

/-!
# Date in the time zone of the environment

What ECMA-262 asks of the time zone of the environment, in runs with others than UTC. The numbers are what V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 gave for
`new Date(…)` and `getTimezoneOffset()`, each started in that zone: the same in all three. -/

namespace Run.TimeZonesTest

open Ecma Ecma.Notation Machine EcmaEngine

/-- The profile of test262, in a zone. -/
def inZone (zone : Utf16) : Profile := { Profile.test262 with timeZone := zone }

/-- What an operation of Date gives for a time value, in a zone: the number, or `none` when the run ends in any other way. -/
def gives (zone : Utf16) (operation : Name) (time : Int) : Option Int :=
  let p := inZone zone
  match Later.program? p with
  | .error _ => none
  | .ok P => match start P (TestHost (Test262.M p)) operation [.num (Binary64.ofMath (.int time))] {} with
    | .error _ => none
    | .ok c => match run 200000 P (TestHost (Test262.M p)) c [] with
      | .done (.num x) _ _ => match Binary64.toMath x with
        | some (.int n) => some n
        | _ => none
      | _ => none

/-- spec 010 FR10 (§21.4.1.26, UTC): a time that clocks show twice is the first of the two, and one that they jump over is as far behind the jump as it would be with the offset before it: in New York an hour in
March and one in November, in Samoa December 30 2011, and in years long before and after. -/
def localToUniversal : Bool :=
  (([1489285800000, 1509845400000, 1509843599999, 1489283999999, 1489287600000, 1325246400000, -3786825600000, 253386403200000].map (gives u%"America/New_York" n%"UTC")) ==
    [1489303800000, 1509859800000, 1509857999999, 1489301999999, 1489302000000, 1325264400000, -3786807838000, 253386417600000].map some) &&
  ([1489285800000, 1325246400000, -3786825600000].map (gives u%"Pacific/Apia" n%"UTC") == [1489235400000, 1325282400000, -3786870784000].map some) &&
  ([1489285800000, 1325246400000, -3786825600000].map (gives u%"Asia/Kathmandu" n%"UTC") == [1489265100000, 1325225700000, -3786846076000].map some) &&
  ([1489285800000, -3786825600000].map (gives u%"UTC" n%"UTC") == [1489285800000, -3786825600000].map some)

/-- spec 010 FR10 (§21.4.1.25, LocalTime): the time that clocks show, by the offset at that instant: the minutes that `getTimezoneOffset` gives, with the other sign. -/
def universalToLocal : Bool :=
  let offsets (zone : Utf16) (times : List Int) : List (Option Int) := times.map fun t => (gives zone n%"LocalTime" t).map fun shown => (t - shown).tdiv 60000
  offsets u%"America/New_York" [0, 1489300199999, 1489302000000, 1509861600000, -3000000000000] == [300, 300, 240, 300, 296].map some &&
    offsets u%"Pacific/Apia" [0, 1325239199999, 1325239200000, 253000000000000] == [660, 600, -840, -780].map some &&
    offsets u%"Europe/Dublin" [0, 1489300200000, 253000000000000] == [-60, 0, -60].map some && offsets u%"UTC" [0, 253000000000000] == [some 0, some 0]

/-- The parameters of an operation, by their names. -/
def parameters (p : Notation.Program) (operation : Name) : Option (List Name) := (p.algs.find? operation).map fun a => a.params.map (·.name)

/-- spec 010 FR10, FR7: an implementation with time zones answers four operations in the place of the steps for one with UTC alone. The program without the later texts has two of them, and Temporal four; each
is there, with the parameters that the answers take, has no steps any more, and nothing else has lost its own. -/
theorem what_is_left_to_the_implementation :
    let texts := [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program, Ecma.Gen.Es2026.AnnexB.Next.Later.program]
    let left (p : Notation.Program) : List Name := (Intl.Zones.withZones p).algs.toList.filterMap fun (id, a) => match a.body, (p.algs.find? id).map (·.body) with
      | .hostDefined, some (Body.steps _) => some id
      | _, _ => none
    texts.map (fun p => (left p).length) = [2, 2, 4] ∧ (texts.flatMap left).all (Intl.Zones.ofZones.contains ·) = true ∧
      parameters Ecma.Gen.Es2026.AnnexB.Next.Later.program n%"GetNamedTimeZoneEpochNanoseconds" = some [n%"timeZoneIdentifier", n%"isoDateTime"] ∧
      (parameters Ecma.Gen.Es2026.program n%"GetNamedTimeZoneEpochNanoseconds").map List.length = some 10 := by
  decide +kernel

#guard localToUniversal
#guard universalToLocal

end Run.TimeZonesTest
