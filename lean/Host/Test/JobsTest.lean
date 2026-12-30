import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Machine.Goes
import Ecma.Terms
import EcmaEngine.Everywhere
import EcmaEngine.HeaderTest
import EcmaEngine.KernelProgram
import Host.Test.Laws
import Host.Test.Program

/-!
# When a job runs

“A Job is an Abstract Closure with no parameters that initiates an ECMAScript computation when no other ECMAScript computation is currently in
progress”, and the implementation invokes it “when there is no running context in the agent for which the job is scheduled and that agent's execution
context stack is empty” (§9.5). That is about the main loop, `TestHost.RunTasks`, and not about one operation of the host, so `Host.Laws` leaves it to
this module. The loop gives every job to `TestHost.RunJob`, whose steps are run here, for every host, model and store.
-/

namespace Host.Test
open Ecma Ecma.Machine Ecma.Notation

/-- The test host's own algorithms, lowered. -/
def lowered : Machine.Program := lower program EcmaEngine.KernelTest.parser

/-- The code of an algorithm of the test host. -/
def codeOf (a : AlgId) : Array Line := match lowered.def? a with
  | some (.proc q) => q.code
  | _ => #[]

/-- The instructions of `TestHost.RunJob`. -/
def runJobCode : List Instr := [
  .assert (.pred .contextStackEmpty []),
  .eval 1 (.field (.var 0) n%"ScriptOrModule"),
  .branch (.is (.var 1) (.lit .null)) 1, .jump 5,
  .eval 2 (.prim .newContext []),
  .act .setComponent [.var 2, .lit (.enum n%"Function"), .lit .null],
  .act .setComponent [.var 2, .lit (.enum n%"Realm"), .field (.var 1) n%"Realm"],
  .act .setComponent [.var 2, .lit (.enum n%"ScriptOrModule"), .var 1],
  .act .pushContext [.var 2],
  .eval 3 (.prim .newContext []),
  .act .setComponent [.var 3, .lit (.enum n%"Function"), .lit .null],
  .act .setComponent [.var 3, .lit (.enum n%"Realm"), .field (.var 0) n%"Realm"],
  .act .setComponent [.var 3, .lit (.enum n%"ScriptOrModule"), .lit .null],
  .act .pushContext [.var 3],
  .call 5 .value [.field (.var 0) n%"Job"],
  .call 4 (.alg n%"Completion") [.var 5],
  .act .removeContext [.var 3],
  .branch (.is (.var 1) (.lit .null)) 1, .jump 1,
  .act .removeContext [.prim .runningContext []],
  .assert (.pred .contextStackEmpty []),
  .branch (.isA (.var 4) (.completion .abrupt .any)) 1,
  .call 5 (.alg n%"HostReportError") [.field (.var 4) n%"Value"],
  .ret (.lit (.enum n%"unused"))]

/-- A program that has the test host's steps for running a job. What else is in it makes no difference: it can be linked with any standard. -/
def RunsJobs (P : Machine.Program) : Prop := P.def? n%"TestHost.RunJob" = lowered.def? n%"TestHost.RunJob"

theorem fetch_runJob {P : Machine.Program} (hP : RunsJobs P) {pc : Nat} {i : Instr} (h : runJobCode[pc]? = some i) :
    ∃ p, fetch P n%"TestHost.RunJob" pc = some ⟨p, i⟩ := by
  have hf : fetch P n%"TestHost.RunJob" pc = item? (codeOf n%"TestHost.RunJob") pc := by
    unfold fetch
    rw [hP]
    rfl
  have hc : (codeOf n%"TestHost.RunJob").toList.map (·.instr) = runJobCode := by rfl
  rw [← hc, List.getElem?_map] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨l.at, by rw [hf, item?_eq]; simpa [itemAt?] using hl⟩

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {ag : Ref}

/-! ## One instruction after the other -/

/-- An activation of `TestHost.RunJob` at an instruction. -/
abbrev at_ (pc : Nat) (L : Locals M) (dst : Nat) : Frame M.toSorts := .alg n%"TestHost.RunJob" pc L dst

/-- spec 014 FR2, spec 011 FR9 (§9.5): no job runs while another computation is in progress. With a context on the execution context stack,
`TestHost.RunJob` stops at its first step, and says which assertion fails. -/
theorem no_job_on_a_context (hP : RunsJobs P) (c : Ref) (cx : List Ref) (L : Locals M) (dst : Nat) (below : List (Frame M.toSorts)) (h : H.State)
    (m : Nat) : ∃ p, step P H ⟨at_ 0 L dst :: below, c :: cx, ag, σ, h, m⟩ =
      .stop (.assertionFailed n%"TestHost.RunJob" p) ⟨at_ 0 L dst :: below, c :: cx, ag, σ, h, m + 1⟩ := by
  obtain ⟨p, hf⟩ := fetch_runJob hP (pc := 0) rfl
  exact ⟨p, by rw [step_at hf]; rfl⟩

/-! ## What becomes of the store -/

/-- What was there is there still, with the same fields. -/
def Keeps (σ σ' : M.Store) : Prop := ∀ r, M.kind σ r ≠ none → M.kind σ' r ≠ none ∧ ∀ f, M.field σ' r f = M.field σ r f

theorem Keeps.refl (σ : M.Store) : Keeps σ σ := fun _ h => ⟨h, fun _ => rfl⟩

theorem Keeps.trans {σ' σ'' : M.Store} (h : Keeps σ σ') (h' : Keeps σ' σ'') : Keeps σ σ'' := fun r hr =>
  ⟨(h' r (h r hr).1).1, fun f => ((h' r (h r hr).1).2 f).trans ((h r hr).2 f)⟩

theorem field_of_contents {σ σ' : M.Store} {r r' : Ref} (h : (M.contents σ r).fields = (M.contents σ' r').fields) (f : Name) :
    M.field σ r f = M.field σ' r' f := by
  rw [M.laws.fields_eq, M.laws.fields_eq]
  exact congrArg (fun fs => (find? f fs).getD .absent) h

theorem alloc_keeps (σ : M.Store) (k : Name) (fs : List (Name × Value M)) :
    Keeps σ (M.alloc σ k fs).2 ∧ M.kind σ (M.alloc σ k fs).1 = none ∧ M.kind (M.alloc σ k fs).2 (M.alloc σ k fs).1 = some k := by
  have fresh : M.kind σ (M.alloc σ k fs).1 = none := congrArg Contents.kind (M.laws.alloc_new σ k fs)
  refine ⟨fun r hr => ?_, fresh, ?_⟩
  · have ne : r ≠ (M.alloc σ k fs).1 := by rintro rfl; exact hr fresh
    have h := M.laws.alloc_contents σ k fs r
    rw [ite_eq_right ne] at h
    exact ⟨by have := congrArg Contents.kind h; simp only [Ops.contents] at this; rw [this]; exact hr,
      field_of_contents (congrArg Contents.fields h)⟩
  · have h := M.laws.alloc_contents σ k fs (M.alloc σ k fs).1
    rw [ite_eq_left rfl] at h
    exact congrArg Contents.kind h

/-- After steps that made contexts and set their fields: `σ` keeps what was in `σ₀`, and `c` is new in it. -/
structure New (σ₀ σ : M.Store) (c : Ref) : Prop where
  keeps : Keeps σ₀ σ
  new : M.kind σ₀ c = none
  there : M.kind σ c ≠ none

theorem New.setField {σ₀ : M.Store} {c : Ref} (h : New σ₀ σ c) (f : Name) (v : Value M) : New σ₀ (M.setField σ c f v) c := by
  have changed := M.laws.setField_eq σ c f v h.there
  have other : ∀ r, r ≠ c → M.contents (M.setField σ c f v) r = M.contents σ r := fun r hr => by rw [changed r, ite_eq_right hr]
  refine ⟨fun r hr => ?_, h.new, ?_⟩
  · have ne : r ≠ c := by rintro rfl; exact hr h.new
    have he := other r ne
    have old := h.keeps r hr
    exact ⟨by have := congrArg Contents.kind he; simp only [Ops.contents] at this; rw [this]; exact old.1,
      fun g => (field_of_contents (congrArg Contents.fields he) g).trans (old.2 g)⟩
  · have := congrArg Contents.kind (changed c)
    rw [ite_eq_left rfl] at this
    simp only [Ops.contents] at this
    rw [this]; exact h.there

theorem New.alloc {σ₀ : M.Store} (h : Keeps σ₀ σ) (k : Name) (fs : List (Name × Value M)) :
    New σ₀ (M.alloc σ k fs).2 (M.alloc σ k fs).1 := by
  obtain ⟨h₁, h₂, h₃⟩ := alloc_keeps σ k fs
  refine ⟨h.trans h₁, ?_, by rw [h₃]; exact nofun⟩
  cases hk : M.kind σ₀ (M.alloc σ k fs).1 with
  | none => rfl
  | some _ => exact absurd h₂ (h _ (by rw [hk]; exact nofun)).1

/-- What a field is after one of them was set. -/
theorem field_set {c : Ref} (h : M.kind σ c ≠ none) (f g : Name) (v : Value M) :
    M.field (M.setField σ c f v) c g = if g = f then v else M.field σ c g := M.laws.field_setField σ c f g v h

/-! ## A new context on the stack -/

/-- The lowered code of `Program.push`: a new context in the local `d`, with these components. -/
def pushCode (d : Nat) (realm script : Exp) : List Instr := [
  .eval d (.prim .newContext []),
  .act .setComponent [.var d, .lit (.enum n%"Function"), .lit .null],
  .act .setComponent [.var d, .lit (.enum n%"Realm"), realm],
  .act .setComponent [.var d, .lit (.enum n%"ScriptOrModule"), script],
  .act .pushContext [.var d]]

/-- One argument that has a value. -/
theorem evalArgs_one {E : Env M} {L : Locals M} {e : Exp} {v : Value M} {σ' : M.Store} (h : eval E L e σ = .ok v σ') :
    evalArgs E L [e] σ = .ok [v] σ' := by
  cases e with
  | var i =>
    have h : readLocal (local? L i) σ = .ok v σ' := h
    show prependTo (local? L i) (.ok [] σ) = _
    unfold readLocal at h
    split at h
    · cases h
    · cases h; rfl
  | _ => show andThen _ _ = _; rw [h]; rfl

theorem pushes {E : Env M} {c : Ref} {cx : List Ref} (h : Act.depth? σ cx = none) : Act.run .pushContext E [.record c] σ cx = .ok σ (c :: cx) := by
  show Act.pushContext E [.record c] σ cx = _
  unfold Act.pushContext
  simp only [h]

section push
variable {pc d dst : Nat} {L : Locals M} {below : List (Frame M.toSorts)} {cx : List Ref} {realm script : Exp} {v w : Value M}

/-- A context that these steps made, and what is on the stack below it. -/
structure Pushed (σ₀ σ : M.Store) (c : Ref) (v w : Value M) : Prop extends New σ₀ σ c where
  realm : M.field σ c n%"Realm" = v
  script : M.field σ c n%"ScriptOrModule" = w
  depth : M.field σ c n%"depth" = .absent

theorem push_comes (hP : RunsJobs P) (hc : ∀ i ins, (pushCode d realm script)[i]? = some ins → runJobCode[pc + i]? = some ins) (hd : d < L.size)
    (hcx : ∀ c σ', New σ σ' c → Act.depth? σ' cx = none)
    (hr : ∀ c σ', New σ σ' c → eval ⟨P, below, cx, ag⟩ (setLocal L d (.record c)) realm σ' = .ok v σ')
    (hs : ∀ c σ', New σ σ' c → eval ⟨P, below, cx, ag⟩ (setLocal L d (.record c)) script σ' = .ok w σ') :
    ∃ c σ', Comes P H ag 5 cx (at_ pc L dst :: below) σ (c :: cx) (at_ (pc + 5) (setLocal L d (.record c)) dst :: below) σ' ∧ Pushed σ σ' c v w := by
  have at' (i : Nat) {ins : Instr} (h : (pushCode d realm script)[i]? = some ins) := fetch_runJob hP (hc i ins h)
  obtain ⟨_, f₀⟩ := at' 0 rfl
  obtain ⟨_, f₁⟩ := at' 1 rfl
  obtain ⟨_, f₂⟩ := at' 2 rfl
  obtain ⟨_, f₃⟩ := at' 3 rfl
  obtain ⟨_, f₄⟩ := at' 4 rfl
  -- the context
  let c := (M.alloc σ n%"execution context" []).1
  let σ₁ := (M.alloc σ n%"execution context" []).2
  have new₁ : New σ σ₁ c := .alloc (.refl σ) _ _
  have here : local? (setLocal L d (.record c)) d = (.record c : Value M) := local?_same _ hd
  have bare (f : Name) : M.field σ₁ c f = .absent := by
    rw [M.laws.field_alloc σ _ f [] (by simp)]; rfl
  -- its components
  let σ₂ := M.setField σ₁ c n%"Function" .null
  have new₂ : New σ σ₂ c := new₁.setField _ _
  let σ₃ := M.setField σ₂ c n%"Realm" v
  have new₃ : New σ σ₃ c := new₂.setField _ _
  let σ₄ := M.setField σ₃ c n%"ScriptOrModule" w
  have new₄ : New σ σ₄ c := new₃.setField _ _
  have g₀ : Comes P H ag 1 cx (at_ pc L dst :: below) σ cx (at_ (pc + 1) (setLocal L d (.record c)) dst :: below) σ₁ :=
    (goes_eval f₀ rfl).comes
  have arg {f : Name} {e : Exp} {u : Value M} {σ' : M.Store} (he : eval ⟨P, below, cx, ag⟩ (setLocal L d (.record c)) e σ' = .ok u σ') :
      evalArgs ⟨P, below, cx, ag⟩ (setLocal L d (.record c)) [.var d, .lit (.enum f), e] σ' = .ok [.record c, .enum f, u] σ' := by
    show prependTo (local? (setLocal L d (.record c)) d) (prependTo (.enum f) (evalArgs _ _ [e] σ')) = _
    rw [here, evalArgs_one he]; rfl
  have g₁ : Comes P H ag 1 cx (at_ (pc + 1) (setLocal L d (.record c)) dst :: below) σ₁ cx (at_ (pc + 2) (setLocal L d (.record c)) dst :: below) σ₂ :=
    goes_act f₁ (arg rfl) rfl
  have g₂ : Comes P H ag 1 cx (at_ (pc + 2) (setLocal L d (.record c)) dst :: below) σ₂ cx (at_ (pc + 3) (setLocal L d (.record c)) dst :: below) σ₃ :=
    goes_act f₂ (arg (hr c σ₂ new₂)) rfl
  have g₃ : Comes P H ag 1 cx (at_ (pc + 3) (setLocal L d (.record c)) dst :: below) σ₃ cx (at_ (pc + 4) (setLocal L d (.record c)) dst :: below) σ₄ :=
    goes_act f₃ (arg (hs c σ₃ new₃)) rfl
  have top : evalArgs ⟨P, below, cx, ag⟩ (setLocal L d (.record c)) [.var d] σ₄ = .ok [.record c] σ₄ := by
    show prependTo (local? (setLocal L d (.record c)) d) (.ok [] σ₄) = _
    rw [here]; rfl
  have g₄ : Comes P H ag 1 cx (at_ (pc + 4) (setLocal L d (.record c)) dst :: below) σ₄ (c :: cx)
      (at_ (pc + 5) (setLocal L d (.record c)) dst :: below) σ₄ :=
    goes_act f₄ top (pushes (hcx c σ₄ new₄))
  refine ⟨c, σ₄, (((g₀.trans g₁).trans g₂).trans g₃).trans g₄, new₄, ?_, ?_, ?_⟩
  · rw [field_set new₃.there, ite_eq_right (by decide), field_set new₂.there, ite_eq_left rfl]
  · rw [field_set new₃.there, ite_eq_left rfl]
  · rw [field_set new₃.there, ite_eq_right (by decide), field_set new₂.there, ite_eq_right (by decide), field_set new₁.there, ite_eq_right (by decide)]
    exact bare _

end push

/-! ## What holds when a job is invoked -/

/-- The job that the host gave: a Record with the fields [[Job]], [[Realm]] and [[ScriptOrModule]] (`jobRecord`). The last one is a Script Record or a
Module Record, which has a [[Realm]], or *null*. -/
structure IsJob (σ : M.Store) (r : Ref) (job realm script : Value M) : Prop where
  there : M.kind σ r ≠ none
  hasJob : M.field σ r n%"Job" = job ∧ job ≠ .absent
  hasRealm : M.field σ r n%"Realm" = realm ∧ realm ≠ .absent
  hasScript : M.field σ r n%"ScriptOrModule" = script
  isScript : script = .null ∨ ∃ s, script = .record s ∧ M.kind σ s ≠ none ∧ M.field σ s n%"Realm" ≠ .absent

theorem IsJob.keeps {r : Ref} {job realm script : Value M} {σ' : M.Store} (h : IsJob σ r job realm script) (hk : Keeps σ σ') :
    IsJob σ' r job realm script where
  there := (hk r h.there).1
  hasJob := ⟨((hk r h.there).2 _).trans h.hasJob.1, h.hasJob.2⟩
  hasRealm := ⟨((hk r h.there).2 _).trans h.hasRealm.1, h.hasRealm.2⟩
  hasScript := ((hk r h.there).2 _).trans h.hasScript
  isScript := h.isScript.imp id fun ⟨s, h₁, h₂, h₃⟩ => ⟨s, h₁, (hk s h₂).1, by rw [(hk s h₂).2]; exact h₃⟩

theorem eval_field {E : Env M} {L : Locals M} {i : Nat} {r : Ref} {f : Name} {v : Value M} (h : local? L i = .record r) (hv : M.field σ r f = v)
    (hn : v ≠ .absent) : eval E L (.field (.var i) f) σ = .ok v σ := by
  show getField E f (readLocal (local? L i) σ) = _
  rw [h]
  show Prim.fieldOf σ r f = _
  unfold Prim.fieldOf
  rw [hv]
  split
  · exact absurd rfl hn
  · rfl

/-- The script or module of a stack with one context for it, and the job's context on top. -/
theorem active_below {σ' : M.Store} {c o s : Ref} (hc : M.field σ' c n%"ScriptOrModule" = .null) (ho : M.field σ' o n%"ScriptOrModule" = .record s)
    (hr : M.field σ' o n%"Realm" = M.field σ' s n%"Realm") : Terms.IsActiveScriptOrModule σ' [c, o] (.record s) := by
  refine ⟨?_, fun r hr' ec he => ?_⟩
  · unfold Terms.activeScriptOrModule
    simp only [Terms.fromScript, hc, ho]
  · cases hr'
    have : ec = o := by
      simp only [List.find?_cons, hc, ho] at he
      rw [show isSame (.null : Value M) (.record s) = false from rfl, show isSame (.record s : Value M) (.record s) = true from Nat.beq_refl s] at he
      simpa using he.symm
    rw [this]; exact hr

/-- spec 014 FR2, spec 011 FR4 (§9.5, §9.5.5): when `TestHost.RunJob` comes to the call of the job, it has made one or two contexts and nothing else
is on the execution context stack, which was empty before. _scriptOrModule_, the script or module that was active when the job was enqueued, is the
active script or module again, and the topmost context has the job's realm, so that code can be evaluated in it. The job is called without
arguments. -/
theorem job_starts (hP : RunsJobs P) {r : Ref} {job realm script : Value M} (hj : IsJob σ r job realm script) (dst : Nat)
    (below : List (Frame M.toSorts)) :
    ∃ k L σ' stack p, Comes P H ag k [] (at_ 0 (initialLocals [.record r] 7) dst :: below) σ stack (at_ 14 L dst :: below) σ' ∧
      fetch P n%"TestHost.RunJob" 14 = some ⟨p, .call 5 .value [.field (.var 0) n%"Job"]⟩ ∧
      evalArgs ⟨P, below, stack, ag⟩ L [.field (.var 0) n%"Job"] σ' = .ok [job] σ' ∧
      Terms.IsActiveScriptOrModule σ' stack script ∧ (∃ c cs, stack = c :: cs ∧ M.field σ' c n%"Realm" = realm) ∧
      ∀ c ∈ stack, M.kind σ c = none := by
  obtain ⟨_, f₀⟩ := fetch_runJob hP (pc := 0) rfl
  obtain ⟨_, f₁⟩ := fetch_runJob hP (pc := 1) rfl
  obtain ⟨_, f₂⟩ := fetch_runJob hP (pc := 2) rfl
  obtain ⟨_, f₃⟩ := fetch_runJob hP (pc := 3) rfl
  obtain ⟨p, f₁₄⟩ := fetch_runJob hP (pc := 14) rfl
  let L₀ : Locals M := initialLocals [.record r] 7
  let L₁ := setLocal L₀ 1 script
  have size₀ : L₀.size = 7 := rfl
  have size₁ : L₁.size = 7 := by rw [size_setLocal]; exact size₀
  have at₀ : local? L₀ 0 = .record r := rfl
  have at₁ : local? L₁ 0 = .record r := by rw [local?_apart _ (by decide)]; rfl
  have there : script ≠ .absent := by rcases hj.isScript with rfl | ⟨s, rfl, _⟩ <;> exact nofun
  have g₀ : Comes P H ag 1 [] (at_ 0 L₀ dst :: below) σ [] (at_ 1 L₀ dst :: below) σ := (goes_assert f₀ rfl).comes
  have g₁ : Comes P H ag 1 [] (at_ 1 L₀ dst :: below) σ [] (at_ 2 L₁ dst :: below) σ := (goes_eval f₁ (eval_field at₀ hj.hasScript there)).comes
  have read (E : Env M) (σ' : M.Store) : eval E L₁ (.var 1) σ' = .ok script σ' := by
    show readLocal (local? L₁ 1) σ' = _
    rw [local?_same _ (by rw [size₀]; decide)]
    unfold readLocal
    split
    · exact absurd rfl there
    · rfl
  have isNull (E : Env M) : test E L₁ (.is (.var 1) (.lit .null)) σ = .ok (isSame script .null) σ := by
    simp only [test, evalAll, read, andThen, prependTo, aboutAll, areSame, Res.ofExcept]
    rfl
  rcases hj.isScript with hn | ⟨s, hs, hs₁, hs₂⟩
  · -- no script: the job's context alone
    subst hn
    have g₂ : Comes P H ag 1 [] (at_ 2 L₁ dst :: below) σ [] (at_ 3 L₁ dst :: below) σ := (goes_yes f₂ (isNull _)).comes
    have g₃ : Comes P H ag 1 [] (at_ 3 L₁ dst :: below) σ [] (at_ 9 L₁ dst :: below) σ := (goes_jump f₃).comes
    obtain ⟨c, σ₂, g₄, h⟩ := push_comes (H := H) (ag := ag) (σ := σ) (L := L₁) (below := below) (cx := []) (pc := 9) (d := 3) (dst := dst)
      (v := realm) (w := .null) (realm := .field (.var 0) n%"Realm") (script := .lit .null) hP (fun i ins => by
        intro h; have : i < 5 := (List.getElem?_eq_some_iff.1 h).1
        match i, this with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact h) (by rw [size₁]; decide) (fun _ _ _ => rfl)
      (fun c σ' h => eval_field (by rw [local?_apart _ (by decide)]; exact at₁) (hj.keeps h.keeps).hasRealm.1 hj.hasRealm.2) (fun _ _ _ => rfl)
    refine ⟨_, _, σ₂, [c], p, (((g₀.trans g₁).trans g₂).trans g₃).trans g₄, f₁₄, ?_, ⟨?_, nofun⟩, ⟨c, [], rfl, h.realm⟩, ?_⟩
    · exact evalArgs_one (eval_field (by rw [local?_apart _ (by decide)]; exact at₁) (hj.keeps h.keeps).hasJob.1 hj.hasJob.2)
    · unfold Terms.activeScriptOrModule
      simp only [Terms.fromScript, h.script]
    · intro x hx; rw [List.mem_singleton.1 hx]; exact h.new
  · -- a script: a context for it, and the job's
    subst hs
    have g₂ : Comes P H ag 1 [] (at_ 2 L₁ dst :: below) σ [] (at_ 4 L₁ dst :: below) σ := (goes_no f₂ (isNull _)).comes
    obtain ⟨o, σ₂, g₃, h⟩ := push_comes (H := H) (ag := ag) (σ := σ) (L := L₁) (below := below) (cx := []) (pc := 4) (d := 2) (dst := dst)
      (v := M.field σ s n%"Realm") (w := .record s) (realm := .field (.var 1) n%"Realm") (script := .var 1) hP (fun i ins => by
        intro h; have : i < 5 := (List.getElem?_eq_some_iff.1 h).1
        match i, this with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact h) (by rw [size₁]; decide) (fun _ _ _ => rfl)
      (fun c σ' h => eval_field (by rw [local?_apart _ (by decide)]; exact local?_same _ (by rw [size₀]; decide)) ((h.keeps s hs₁).2 _) hs₂)
      (fun c σ' _ => by
        show readLocal (local? _ 1) σ' = _
        rw [local?_apart _ (by decide), local?_same _ (by rw [size₀]; decide)]; rfl)
    have hj₂ := hj.keeps h.keeps
    let L₂ := setLocal L₁ 2 (.record o)
    have at₂ : local? L₂ 0 = .record r := by rw [local?_apart _ (by decide)]; exact at₁
    obtain ⟨c, σ₃, g₄, h'⟩ := push_comes (H := H) (ag := ag) (σ := σ₂) (L := L₂) (below := below) (cx := [o]) (pc := 9) (d := 3) (dst := dst)
      (v := realm) (w := .null) (realm := .field (.var 0) n%"Realm") (script := .lit .null) hP (fun i ins => by
        intro h; have : i < 5 := (List.getElem?_eq_some_iff.1 h).1
        match i, this with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact h) (by rw [size_setLocal, size₁]; decide)
      (fun c σ' hn => by
        show (match M.field σ' o n%"depth" with | .math (.int (.ofNat n)) => some n | _ => none) = none
        rw [(hn.keeps o h.there).2, h.depth])
      (fun c σ' h => eval_field (by rw [local?_apart _ (by decide)]; exact at₂) (hj₂.keeps h.keeps).hasRealm.1 hj.hasRealm.2) (fun _ _ _ => rfl)
    have old (f : Name) : M.field σ₃ o f = M.field σ₂ o f := (h'.keeps o h.there).2 f
    refine ⟨_, _, σ₃, [c, o], p, (((g₀.trans g₁).trans g₂).trans g₃).trans g₄, f₁₄, ?_, ?_, ⟨c, [o], rfl, h'.realm⟩, ?_⟩
    · exact evalArgs_one (eval_field (by rw [local?_apart _ (by decide)]; exact at₂) (hj₂.keeps h'.keeps).hasJob.1 hj.hasJob.2)
    · refine active_below h'.script (by rw [old]; exact h.script) ?_
      rw [old, h.realm, ((h.keeps.trans h'.keeps) s hs₁).2]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hk : M.kind σ x with
        | none => rfl
        | some _ => exact absurd h'.new (h.keeps x (by rw [hk]; exact nofun)).1
      · rw [List.mem_singleton.1 hx]; exact h.new

/-- Taking a context off the stack that is on its top. -/
theorem removes {E : Env M} {c : Ref} {cx : List Ref} : ∃ σ', Act.run .removeContext E [.record c] σ (c :: cx) = .ok σ' cx := by
  refine ⟨Act.forgetDepth σ (c :: cx), ?_⟩
  show Act.removeContext E [.record c] σ (c :: cx) = _
  unfold Act.removeContext
  simp only [Nat.beq_refl]

/-- spec 014 FR2, spec 011 FR4 (§9.5): “… after which the execution context stack must be empty.” When the job has returned and left the stack as it was
when it started, `TestHost.RunJob` takes its contexts off, and the stack is empty. A stack that isn't stops the machine at the assertion after that, as
`no_job_on_a_context` says of the one before the job. -/
theorem job_ends (hP : RunsJobs P) {L : Locals M} {c : Ref} {o? : Option Ref} (h₃ : local? L 3 = .record c)
    (h₁ : isSame (local? L 1) .null = o?.isNone) (there : local? L 1 ≠ .absent) (dst : Nat) (below : List (Frame M.toSorts)) :
    ∃ k σ', Comes P H ag k (c :: o?.toList) (at_ 16 L dst :: below) σ [] (at_ 21 L dst :: below) σ' := by
  obtain ⟨_, f₀⟩ := fetch_runJob hP (pc := 16) rfl
  obtain ⟨_, f₁⟩ := fetch_runJob hP (pc := 17) rfl
  obtain ⟨_, f₂⟩ := fetch_runJob hP (pc := 18) rfl
  obtain ⟨_, f₃⟩ := fetch_runJob hP (pc := 19) rfl
  obtain ⟨_, f₄⟩ := fetch_runJob hP (pc := 20) rfl
  obtain ⟨σ₁, r₁⟩ := removes (σ := σ) (E := ⟨P, below, c :: o?.toList, ag⟩) (c := c) (cx := o?.toList)
  have g₀ : Comes P H ag 1 (c :: o?.toList) (at_ 16 L dst :: below) σ o?.toList (at_ 17 L dst :: below) σ₁ := goes_act f₀ (by
    show prependTo (local? L 3) (.ok [] σ) = _
    rw [h₃]; rfl) r₁
  have isNull (E : Env M) : test E L (.is (.var 1) (.lit .null)) σ₁ = .ok o?.isNone σ₁ := by
    have : eval E L (.var 1) σ₁ = .ok (local? L 1) σ₁ := by
      show readLocal (local? L 1) σ₁ = _
      unfold readLocal
      split
      · next h => exact absurd h there
      · rfl
    simp only [test, evalAll, this, andThen, prependTo, aboutAll, areSame, Res.ofExcept]
    rw [← h₁]; rfl
  cases o? with
  | none =>
    have g₁ : Comes P H ag 1 [] (at_ 17 L dst :: below) σ₁ [] (at_ 18 L dst :: below) σ₁ := (goes_yes f₁ (isNull _)).comes
    have g₂ : Comes P H ag 1 [] (at_ 18 L dst :: below) σ₁ [] (at_ 20 L dst :: below) σ₁ := (goes_jump f₂).comes
    have g₃ : Comes P H ag 1 [] (at_ 20 L dst :: below) σ₁ [] (at_ 21 L dst :: below) σ₁ := (goes_assert f₄ rfl).comes
    exact ⟨_, σ₁, ((g₀.trans g₁).trans g₂).trans g₃⟩
  | some o =>
    have g₁ : Comes P H ag 1 [o] (at_ 17 L dst :: below) σ₁ [o] (at_ 19 L dst :: below) σ₁ := (goes_no f₁ (isNull _)).comes
    obtain ⟨σ₂, r₂⟩ := removes (σ := σ₁) (E := ⟨P, below, [o], ag⟩) (c := o) (cx := [])
    have g₂ : Comes P H ag 1 [o] (at_ 19 L dst :: below) σ₁ [] (at_ 20 L dst :: below) σ₂ := goes_act f₃ rfl r₂
    have g₃ : Comes P H ag 1 [] (at_ 20 L dst :: below) σ₂ [] (at_ 21 L dst :: below) σ₂ := (goes_assert f₄ rfl).comes
    exact ⟨_, σ₂, ((g₀.trans g₁).trans g₂).trans g₃⟩

/-! ## Every job, and who invokes one -/

open EcmaEngine.Everywhere

/-- How many parameters each Job Abstract Closure has that some steps make. -/
def jobs : Look Nat := { expr := fun | .closure true ps _ _ => [ps.length] | _ => [] }

/-- Each call of the closure in the [[Job]] of a Record, with the number of its arguments. -/
def invocations : Look Nat := { expr := fun | .apply (.field _ n%"Job") es => [es.length] | _ => [] }

/-- What no algorithm of ECMA-262 has: a Job Abstract Closure with a parameter, and a call of the closure in the [[Job]] of a Record. -/
def wrongJobs : Look Unit := { expr := fun
  | .closure true (_ :: _) _ _ => [()]
  | .apply (.field _ f) _ => match Nat.beq f n%"Job" with | true => [()] | false => []
  | _ => [] }

/-- Whether every job that an algorithm makes has no parameters, and the algorithm invokes none itself. -/
def onlyMakesJobs (a : Alg) : Bool := (found wrongJobs a).isEmpty

/-- The algorithms of the test host, and those that it defines for ECMA-262's hooks. -/
def ofTheHost : List Alg := algs program ++ program.fills

/-- The calls of an operation in an algorithm, by its lowered code. -/
def callsOf (P : Machine.Program) (f : AlgId) : List AlgId :=
  (P.defs.toList.flatMap (·.2)).flatMap fun (a, d) => match d with
    | .proc q => q.code.toList.filterMap fun l => match l.instr with
      | .call _ (.alg g) _ => if Nat.beq f g then some a else none
      | _ => none
    | .host => []

/-- No step of ES2026 with Annex B makes a job with a parameter, or invokes one. -/
theorem jobs_of_ecma262 : ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, onlyMakesJobs a = true := by
  refine forall_algs (of_parts onlyMakesJobs 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- spec 014 FR2 (§9.5): “A Job is an Abstract Closure with no parameters”: every one that the steps of ES2026 make is, with Annex B, and so is the
one of the test host. And no step of ES2026 invokes the job of a Record: that is for the host. -/
theorem jobs_have_no_parameters :
    (∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, onlyMakesJobs a = true) ∧ ofTheHost.flatMap (found jobs) = [0] :=
  ⟨jobs_of_ecma262, by decide +kernel⟩

/-- spec 010 FR12 (§6.2.4): "Implementation-defined callable objects must return either a normal completion or a throw completion." The functions of the test host are the only ones that ES2026 does
not define: each returns a Completion Record, and no step of one makes a Completion Record of another kind and returns it. -/
theorem functions_of_the_host :
    let functions := ofTheHost.filter EcmaEngine.HeaderTest.isFunctionOrMethod
    functions.isEmpty = false ∧ functions.all (fun a => a.completion && (EcmaEngine.HeaderTest.others (stepsOf a)).isEmpty) = true := by decide +kernel

/-- spec 014 FR2 (§9.5): “Only one Job may be actively undergoing evaluation at any point in time in an agent.” `TestHost.RunJob` is the only
algorithm of the test host that invokes one, without arguments; `TestHost.RunTasks` is the only one that calls it and the only one that takes jobs.
It has one place for a promise job and one for the others, and between two calls of `TestHost.RunJob` the first one has returned. -/
theorem only_RunJob_invokes_jobs :
    (ofTheHost.filterMap fun a => match found invocations a with | [] => none | ns => some (a.id, ns)) = [(n%"TestHost.RunJob", [0])] ∧
    [n%"HostTakeJob", n%"HostTakeTask"].map (callsOf lowered) = [[n%"TestHost.RunTasks"], [n%"TestHost.RunTasks"]] ∧
    callsOf lowered n%"TestHost.RunJob" = [n%"TestHost.RunTasks", n%"TestHost.RunTasks"] := by
  decide +kernel

/-- spec 014 FR2, spec 005 FR13 (§9.5): a job with a parameter is found, inside of an "if" in another closure as well, and so is a step that invokes a
job. -/
theorem wrong_jobs_are_found :
    let job (ps : List Param) : Expr := .closure true ps [] [.return_ 1 unused]
    let inside (e : Expr) : Alg := operation n%"A" [] [.perform 1 (.closure false [] [] [.if_ 1 stackIsEmpty [.let_ 2 n%"x" e] []])]
    onlyMakesJobs (inside (job [])) = true ∧ onlyMakesJobs (inside (job [{ name := n%"x" }])) = false ∧
      onlyMakesJobs (inside (.apply (.field (var n%"x") n%"Job") [])) = false := by decide +kernel

/-- spec 014 FR2, spec 005 FR13 (§9.5.5): the context of the job alone, whose ScriptOrModule is *null*, is not enough: no script is active then. -/
theorem not_without_a_context_for_the_script {c s : Ref} (hc : M.field σ c n%"ScriptOrModule" = .null) :
    ¬ Terms.IsActiveScriptOrModule σ [c] (.record s) := fun h => by
  have := h.isActive
  unfold Terms.activeScriptOrModule at this
  simp only [Terms.fromScript, hc] at this
  cases this

/-! ## A run of the main loop -/

/-- A Script Record of a realm, as far as these steps look at one. -/
def scriptOf (x : Name) : Expr := .record n%"Script Record" [n%"Realm"] [var x]

/-- A job that reports `name` and whether `script` is the active script, and then does something more. -/
def reporting (name : Utf16) (script : Name) (more : List Step) : Expr :=
  .closure true [] [script, n%"realm"] (.if_ 1 (.is (.call n%"GetActiveScriptOrModule" []) (var script))
    [.perform 2 (.call n%"HostReport" [agentRecord, .lit (.string name)])] [] :: more)

def enqueue (p : StepPath) (job : Expr) : Step := .perform p (.call n%"HostEnqueuePromiseJob" [job, var n%"realm"])

/-- Two scripts enqueue jobs, one after the other: “a” of the first adds “d” when it runs, “b” of the second throws, and “c” is of the first again. Then
the main loop runs. -/
def threeScripts : Machine.Program :=
  let turn (p : StepPath) (script : Name) (body : List Step) : List Step :=
    push p n%"context" (var n%"realm") (var script) ++ body ++ [.act (p + 1) .removeContext [var n%"context"]]
  let main : List Step := [.let_ 1 n%"realm" (.record n%"Realm Record" [] []), .let_ 2 n%"first" (scriptOf n%"realm"),
      .let_ 3 n%"second" (scriptOf n%"realm")] ++
    turn 4 n%"first" [enqueue 5 (reporting u%"a" n%"first" [enqueue 6 (reporting u%"d" n%"first" [.return_ 7 unused]), .return_ 8 unused])] ++
    turn 9 n%"second" [enqueue 10 (reporting u%"b" n%"second" [.return_ 11 (.call n%"ThrowCompletion" [.lit (.string u%"e")])])] ++
    turn 12 n%"first" [enqueue 13 (reporting u%"c" n%"first" [.return_ 14 unused])] ++
    [.perform 15 (.call n%"TestHost.RunTasks" []), .return_ 16 unused]
  let standard := [Ecma.Gen.Es2026.«Completion», Ecma.Gen.Es2026.«ThrowCompletion», Ecma.Gen.Es2026.«ClearKeptObjects»,
    Ecma.Gen.Es2026.«GetActiveScriptOrModule»]
  lower { algs := .ofEntries ((operation n%"Main" [] main :: runJob :: runTasks :: enqueuePromiseJob :: standard ++ atoms).map fun a => (a.id, a)) }
    EcmaEngine.KernelTest.parser

abbrev Exact : Model := EcmaEngine.model .test262

/-- What the jobs of a program report, and the errors that nothing caught. -/
def reportsOf (P : Machine.Program) : Option (List (List Nat) × List String) :=
  match Machine.start P (environment Exact).toOps n%"Main" [] {} with
  | .ok c => match Machine.run 1000 P (environment Exact).toOps c [] with
    | .done _ c _ => (c.host.reports.mapM fun (r : Report Exact) => match r.text with
      | .str s => some (Exact.strUnits s)
      | _ => none).map fun rs => (rs, (State.ledger (M := Exact) c.host).errors.map ErrorReport.message)
    | _ => none
  | .error _ => none

/-- spec 014 FR9, FR2 (§9.5, §9.5.5): “Jobs must run in the same order as the HostEnqueuePromiseJob invocations that scheduled them”, one that a job
adds after all others, each with the script active that enqueued it, and an error in one of them doesn't stop the others. -/
theorem the_main_loop : reportsOf threeScripts = some ([[0x61], [0x62], [0x63], [0x64]], ["e"]) := by decide +kernel

end Host.Test
