import EcmaEngine.Model
import Web.Ops

/-!
# Cases for the state of a page

What may happen in a state (spec 020 FR5, FR6, FR8), and what each choice does to it, on states small
enough to read. The kernel computes every one of them.
-/

namespace Web.Cases

open Ecma Host State

abbrev M : Model := EcmaEngine.model .v8

/-- Work whose steps do not matter here. -/
def work (cause : CauseId := 0) : Work M := ⟨.undefined, cause⟩

def task (source : Name) (cause : CauseId := 0) : Task M := ⟨work cause, source, none⟩

def timer (key milliseconds : Nat) (start : Nat := 0) (cause : CauseId := 0) : Timer M :=
  ⟨work cause, key, u%"setTimeout", start, milliseconds⟩

def ms (n : Nat) : Nat := n * 1000000

/-! ## Tasks -/

/-- spec 020 FR5: every queue with a task may go next, and a queue without one may not. -/
theorem next_task_within_rules :
    ({ tasks := [task n%"timer task source", task n%"DOM manipulation task source"] } :
    State M).offers = [.nextTask 0, .nextTask 3] := by decide +kernel

/-- spec 020 FR5: a queue gives its first task, whatever the other queues hold. -/
theorem queue_gives_its_first_task :
    ((takeTask n%"timer task source" [task n%"networking task source" 1,
      task n%"timer task source" 2, task n%"timer task source" 3]).map fun p =>
    (p.1.cause, p.2.map (·.cause))) = some (2, [1, 3]) := by decide +kernel

/-- spec 020 FR5: every task source the environment queues tasks on has a queue of its own. -/
theorem sources_are_distinct : sources.Nodup := by decide +kernel

/-! ## Timers -/

/-- spec 020 FR6: a timer fires only when its time has come on the clock; until then the clock may
move to that time. -/
theorem timer_fires_only_when_due :
    ({ timers := [timer 0 10] } : State M).offers = [.now (ms 10)] ∧
    ({ timers := [timer 0 10], clock := ms 10 } : State M).offers = [.timerFires 0] := by
  decide +kernel

/-- spec 020 FR6: “Wait until any invocations of this algorithm that had the same global and
orderingIdentifier, that started before this one, and whose milliseconds is less than or equal to this
one's, have completed.” The second timer waits for the first, which is as long. -/
theorem equal_timers_fire_in_order :
    ({ timers := [timer 0 10, timer 1 10], clock := ms 10 } : State M).offers = [.timerFires 0] := by
  decide +kernel

/-- spec 020 FR6: a shorter timer set later does not wait for a longer one. -/
theorem shorter_timer_does_not_wait :
    ({ timers := [timer 0 10, timer 1 5 (ms 1)], clock := ms 10 } : State M).offers =
      [.timerFires 0, .timerFires 1] := by decide +kernel

/-- spec 020 FR6: a timer that is due may be late, so the clock may move on to the next one. -/
theorem due_timer_may_be_late :
    ({ timers := [timer 0 10, timer 1 5 (ms 6)], clock := ms 10 } : State M).offers =
      [.timerFires 0, .now (ms 11)] := by decide +kernel

/-! ## Requests -/

def save : OpenRequest M := ⟨work 1, 0, u%"GET", u%"/save"⟩

def ok : ResponseSpec := .response { status := 200, statusText := "OK".toUTF8 }

/-- spec 020 FR9: an open request may be answered with each response of its route, and with nothing
else. -/
theorem response_answers_open_request :
    ({ requests := [save], server := [⟨u%"GET", u%"/save", [ok, .networkError]⟩,
        ⟨u%"GET", u%"/other", [ok]⟩] } : State M).offers =
      [.response 0 ok, .response 0 .networkError] := by decide +kernel

/-- spec 020 FR9: a request the server model has no route for stays open. -/
theorem no_route_no_response :
    ({ requests := [save], server := [⟨u%"POST", u%"/save", [ok]⟩] } : State M).offers = [] := by
  decide +kernel

/-! ## User events -/

/-- spec 020 FR7: an event happens as often as the scenario allows, and then no more. -/
theorem events_run_out :
    let s : State M := { events := [(.click "#go", 1)] }
    s.offers = [.userEvent (.click "#go")] ∧
      (happen M.empty s (.userEvent (.click "#go"))).2.2.offers = [] := by
  decide +kernel

/-- A page where nothing is left to happen is idle: no choice is allowed. -/
theorem idle_page : ({} : State M).offers = [] := by decide +kernel

/-! ## Causes -/

/-- A ledger where the code of cause 1 runs. -/
def ledger : Ledger := (Ledger.start.begin (.userEvent (.click "#go")) [])

/-- spec 014 FR4: what a timer runs, runs because of the code that set it. -/
theorem cause_of_timer :
    let s : State M := { ledger, timers := [timer 0 10 0 1], clock := ms 10 }
    let l := (happen M.empty s (.timerFires 0)).2.2.ledger
    l.causes.isCausedBy l.current 1 = true := by decide +kernel

/-- spec 014 FR4: what a response runs, runs because of the code that made the request. -/
theorem cause_of_response :
    let s : State M := { ledger, requests := [save] }
    let l := (happen M.empty s (.response 0 .networkError)).2.2.ledger
    l.causes.isCausedBy l.current 1 = true := by decide +kernel

/-- spec 014 FR4: what a user event runs has no earlier cause. -/
theorem cause_of_event :
    let s : State M := { ledger, events := [(.click "#go", 1)] }
    let l := (happen M.empty s (.userEvent (.click "#go"))).2.2.ledger
    l.causes.isCausedBy l.current 0 = false ∧ l.causes.isCausedBy l.current 1 = false := by
  decide +kernel

/-- spec 014 FR4, FR6: a callback runs because of the code that calls it and of the code that registered
it, and the code after it runs because of its own cause again. -/
theorem cause_of_listener :
    let l : Ledger := ledger.begin (.timer 0) []
    let s : State M := { ledger := l }
    (match prepareCallback (Jobs.causeValue 1) 0 M.empty s with
      | .value _ σ s => s.ledger.causes.isCausedBy s.ledger.current 1 &&
          s.ledger.causes.isCausedBy s.ledger.current 2 &&
          (match cleanUpCallback 0 σ s with
            | .value _ _ s => Nat.beq s.ledger.current 2
            | _ => false)
      | _ => false) = true := by decide +kernel

/-- spec 014 FR4, FR6: a promise job runs because of the code that settled the promise and of the code
that registered the reaction, whatever runs when the queue is emptied. -/
theorem cause_of_promise_job :
    -- the load (0), a click whose code registers the reaction (1), a timer whose code settles it (2)
    let l : Ledger := ledger.begin (.timer 0) []
    let registered : State M := { ledger := l.enter 1 }
    (match hooks.makeJobCallback .undefined 0 M.empty registered with
      | .value callback σ s => match enqueuePromiseJob .undefined .null 1 σ { s with ledger := l } with
        | .value _ σ s => match dequeueMicrotask 2 σ { s with ledger := l.enter 0 } with
          | .value _ σ s => match hooks.callJobCallback callback .undefined .undefined 3 σ s with
            | .call _ _ _ s => (s.ledger.causes.isCausedBy s.ledger.current 1,
                s.ledger.causes.isCausedBy s.ledger.current 2,
                s.ledger.causes.isCausedBy s.ledger.current 0)
            | _ => (false, false, true)
          | _ => (false, false, true)
        | _ => (false, false, true)
      | _ => (false, false, true)) = (true, true, false) := by decide +kernel

/-! ## Effects -/

/-- spec 020 FR8: a request is in the effects log when it leaves the page, with its cause. -/
theorem request_logs_effect :
    let s : State M := { ledger }
    (match startRequest (.fetch "" "fetch") (M.strLit u%"GET") (M.strLit u%"/save") .undefined 7 M.empty s with
      | .value _ _ s => s.ledger.effects.map fun e => (e.effect, e.cause, e.step)
      | _ => []) = [(.request (.fetch "" "fetch") "GET" "/save", 1, 7)] := by decide +kernel

/-! ## Text -/

/-- Encoding §4.2: a surrogate pair is one character, and a lone surrogate is U+FFFD. -/
theorem characters_of_surrogates :
    characters [0x61, 0xD83D, 0xDE00, 0xD83D, 0x62, 0xDE00] =
      ['a', '😀', '\uFFFD', 'b', '\uFFFD'] := by decide +kernel

end Web.Cases
