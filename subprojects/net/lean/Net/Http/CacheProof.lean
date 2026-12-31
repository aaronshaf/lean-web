import Net.Http.Cache

/-!
# What the cache of HTTP does with `no-store`

"The no-store response directive indicates that a cache MUST NOT store any part of either the immediate request or the response
and MUST NOT use the response to satisfy any other request" (RFC 9111, 5.2.2.5). Here is the proof of that for `Net.Http.Cache`,
and exactly where it ends.

* `mem_take` says where every response that a cache has after `take` comes from, for any response of a server.
* `Net.no_store_never_reused` is about one response with `no-store`: it is not stored, and whatever the cache answers from what
  it has then is what a response says that it had before.
* `Net.no_store_never_served` is about a cache from its beginning on: no answer that it gives says `no-store`.
-/

namespace Net.Http

/-! ## What is said -/

/-- `new` is the stored response `old` with the part in it that a 206 has (RFC 9111, 3.4). -/
def JoinsPart (rules : CacheRules) (all : List Stored) (request : CacheRequest) (response : Response)
    (requestTime responseTime : Time) (old new : Stored) : Prop :=
  old ∈ all ∧ (request.method = "GET".toUTF8 ∨ request.method = "HEAD".toUTF8) ∧ response.status = 206 ∧
    (old.partition == request.partition && old.uri.isSame request.uri && old.method == request.method &&
      !old.varies request.headers) = true ∧
    old.withPart rules response requestTime responseTime = some new

/-- `old` is a stored response that a `HEAD` agrees with, so that it gets the fields of that (RFC 9111, 4.3.5). -/
def JoinsHead (all : List Stored) (request : CacheRequest) (response : Response) (old : Stored) : Prop :=
  request.method = "HEAD".toUTF8 ∧ response.status = 200 ∧ old ∈ candidates all { request with method := "GET".toUTF8 } ∧
    old.varies request.headers = false ∧
    ((response.headers.value? "ETag").all fun value => old.headers.value? "ETag" == some value) = true ∧
    ((response.headers.value? "Last-Modified").all fun value => old.headers.value? "Last-Modified" == some value) = true ∧
    (((contentLength false response.headers).bind id).all (· = old.content.size)) = true

/-- Whether `take` puts something of a response into one that is stored already, for which it does not ask for `no-store`. -/
def Merges (rules : CacheRules) (all : List Stored) (request : CacheRequest) (response : Response)
    (requestTime responseTime : Time) : Prop :=
  (∃ old new, JoinsPart rules all request response requestTime responseTime old new) ∨
    ∃ old, JoinsHead all request response old

/-- All the ways in which a cache answers without the server: with a response that is fresh or may be stale, with one while it
asks again, with one in the place of an error, and with one that was pushed. -/
inductive Serves (rules : CacheRules) (all : List Stored) (asked : CacheRequest) (now : Time) (served : Response) : Prop where
  | use (isDisconnected isReload : Bool) (h : look rules all asked now isDisconnected isReload = .use served)
  | useAndRevalidate (isDisconnected isReload : Bool) (conditions : Fields)
      (h : look rules all asked now isDisconnected isReload = .useAndRevalidate served conditions)
  | insteadOfError (status : Option Nat) (h : staleIfError rules all asked now status = some served)
  | pushed (h : lookPushed all asked now = some served)

/-- A cache that begins empty, takes responses and pushed ones, and loses any of them at any time (`clear`, or what it evicts). -/
inductive Built (rules : CacheRules) : List Stored → Prop where
  | empty : Built rules []
  | take (all : List Stored) (before : Built rules all) (request : CacheRequest) (response : Response)
      (requestTime responseTime : Time) (hasOwn : Bool) :
      Built rules (take rules all request response requestTime responseTime hasOwn).1
  | push {all : List Stored} (before : Built rules all) (request : CacheRequest) (response : Response) (now : Time)
      {own : Stored} (h : storePushed rules request response now = some own) : Built rules (own :: all)
  | lose {all less : List Stored} (before : Built rules all) (h : ∀ own ∈ less, own ∈ all) : Built rules less

/-! ## Storing -/

/-- A response with `no-store` may not be stored (RFC 9111, 3). -/
theorem canStore_of_forbidsStoring {rules : CacheRules} {request : CacheRequest} {response : Response}
    (h : forbidsStoring rules response = true) : canStore rules request response = false := by
  simp only [forbidsStoring, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [canStore, h.1, h.2, Bool.not_true, Bool.or_false, Bool.and_false, Bool.false_and]

/-- Nor may one to a request with `no-store`, whatever it says itself (RFC 9111, 5.2.1.5). -/
theorem canStore_of_asked {rules : CacheRules} {request : CacheRequest} {response : Response}
    (h : hasDirective (directives request.headers) "no-store" = true) : canStore rules request response = false := by
  simp only [canStore, h, Bool.not_true, Bool.and_false, Bool.false_and]

/-! ## Choosing -/

theorem mem_of_mem_span {α : Type} {p : α → Bool} {all : List α} {a : α}
    (h : a ∈ (all.span p).1 ∨ a ∈ (all.span p).2) : a ∈ all := by
  have loop (all done : List α) (h : a ∈ (List.span.loop p all done).1 ∨ a ∈ (List.span.loop p all done).2) :
      a ∈ done ∨ a ∈ all := by
    induction all generalizing done with
    | nil => simpa [List.span.loop] using h
    | cons b more ih =>
      unfold List.span.loop at h
      split at h
      · rcases ih _ h with h | h
        · rcases List.mem_cons.1 h with h | h
          · exact .inr (h ▸ List.mem_cons_self)
          · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · simpa using h
  simpa using loop all [] h

/-- What a request could get is stored. -/
theorem mem_of_mem_candidates {all : List Stored} {request : CacheRequest} {own : Stored} (h : own ∈ candidates all request) :
    own ∈ all := by
  have fold (later : Stored → Stored → Bool) (own : Stored) (more done : List Stored)
      (h : own ∈ more.foldl (fun done stored => (done.span (later stored)).1 ++ stored :: (done.span (later stored)).2) done) :
      own ∈ done ∨ own ∈ more := by
    induction more generalizing done with
    | nil => exact .inl h
    | cons a more ih =>
      rcases ih _ h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl (mem_of_mem_span (.inl h))
        · rcases List.mem_cons.1 h with h | h
          · exact .inr (h ▸ List.mem_cons_self)
          · exact .inl (mem_of_mem_span (.inr h))
      · exact .inr (List.mem_cons_of_mem _ h)
  rcases fold _ own _ [] h with h | h
  · cases h
  · exact (List.mem_filter.1 h).1

theorem mem_of_chosenFor {all : List Stored} {request : CacheRequest} {own : Stored} (h : chosenFor all request = some own) :
    own ∈ all := by
  simp only [chosenFor, Option.or_eq_some_iff] at h
  rcases h with h | ⟨_, h⟩
  · exact mem_of_mem_candidates (List.mem_filter.1 (List.mem_of_find?_eq_some h)).1
  · exact mem_of_mem_candidates (List.mem_filter.1 (List.mem_of_head? h)).1

/-- What `look` can come to: something without an answer in it, or the answer that the chosen response gives. -/
theorem look_cases {rules : CacheRules} {all : List Stored} {asked : CacheRequest} {now : Time} {isDisconnected isReload : Bool}
    (P : Lookup → Prop) (forward : P .forward) (unavailable : P .unavailable) (revalidate : ∀ fields, P (.revalidate fields))
    (complete : ∀ fields, P (.complete fields))
    (use : ∀ own response, chosenFor all asked = some own → answer own asked now = some response →
      P (.use response) ∧ ∀ fields, P (.useAndRevalidate response fields)) :
    P (look rules all asked now isDisconnected isReload) := by
  have either {c : Prop} [Decidable c] {a b : Lookup} (ha : P a) (hb : P b) : P (if c then a else b) := by
    split <;> assumption
  unfold look
  cases chosen : chosenFor all asked with
  | none =>
    dsimp only
    repeat' first | assumption | exact revalidate _ | refine either ?_ ?_
  | some own =>
    dsimp only
    cases answered : answer own asked now with
    | none =>
      dsimp only
      refine either forward (either unavailable (either forward ?_))
      split
      · split
        · exact complete _
        · exact forward
      · exact forward
    | some response =>
      obtain ⟨use, both⟩ := use own response chosen answered
      dsimp only
      generalize secondsOf (directives asked.headers) "max-age" = age
      generalize secondsOf (directives asked.headers) "max-stale" = stale
      generalize secondsOf (policyOf rules.targets own.headers).1 "stale-while-revalidate" = again
      cases again <;> cases age <;>
        repeat' first | assumption | exact revalidate _ | exact both _ | refine either ?_ ?_

/-- An answer of a cache is what one stored response says, and nothing else has a part in it. -/
theorem Serves.stored {rules : CacheRules} {all : List Stored} {asked : CacheRequest} {now : Time} {served : Response}
    (h : Serves rules all asked now served) : ∃ own ∈ all, answer own asked now = some served := by
  cases h with
  | use isDisconnected isReload h =>
    revert h
    refine look_cases (fun found => found = .use served → _) nofun nofun nofun nofun fun own response chosen answered => ?_
    exact ⟨fun h => ⟨own, mem_of_chosenFor chosen, Lookup.use.inj h ▸ answered⟩, nofun⟩
  | useAndRevalidate isDisconnected isReload conditions h =>
    revert h
    refine look_cases (fun found => found = .useAndRevalidate served conditions → _) nofun nofun nofun nofun
      fun own response chosen answered => ?_
    exact ⟨nofun, fun _ h => ⟨own, mem_of_chosenFor chosen, (Lookup.useAndRevalidate.inj h).1 ▸ answered⟩⟩
  | insteadOfError status h =>
    simp only [staleIfError, bind, Option.bind_eq_some_iff] at h
    obtain ⟨own, chosen, _, _, _, _, h⟩ := h
    exact ⟨own, mem_of_chosenFor chosen, h⟩
  | pushed h =>
    simp only [lookPushed, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, own, chosen, h⟩ := h
    exact ⟨own, mem_of_chosenFor chosen, h⟩

/-! ## Taking -/

theorem mem_invalidate {all : List Stored} {uris : List Uri} {own : Stored} (h : own ∈ invalidate all uris) :
    ∃ old ∈ all, own = old ∨ own = { old with isInvalid := true } := by
  obtain ⟨old, mem, h⟩ := List.mem_map.1 h
  refine ⟨old, mem, ?_⟩
  split at h
  · exact .inr h.symm
  · exact .inl h.symm

/-- `GET` and `HEAD` make nothing invalid. -/
theorem invalidate_of_read {all : List Stored} {request : CacheRequest} {status : Nat} {headers : Fields}
    (h : request.method = "GET".toUTF8 ∨ request.method = "HEAD".toUTF8) :
    invalidate all (invalidated request status headers) = all := by
  have safe : isSafe request.method = true := by
    rcases h with h | h <;> rw [h] <;> decide +kernel
  simp [invalidated, safe, invalidate]

theorem mem_takeHead {rules : CacheRules} {all : List Stored} {request : CacheRequest} {response : Response}
    {requestTime responseTime : Time} {updates : Bool} {own : Stored} (isHead : request.method = "HEAD".toUTF8)
    (isOk : response.status = 200)
    (h : own ∈ takeHead rules all request response.headers requestTime responseTime updates) :
    (∃ old ∈ all, own = old ∨ own = { old with isInvalid := true }) ∨
      updates = true ∧ ∃ old ∈ all, JoinsHead all request response old ∧
        own = old.validated rules response.headers requestTime responseTime := by
  obtain ⟨old, mem, h⟩ := List.mem_map.1 h
  split at h
  · exact .inl ⟨old, mem, .inl h.symm⟩
  · rename_i could
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem, List.mem_filter] at could
    dsimp only at h
    split at h
    · rename_i same
      simp only [Bool.and_eq_true] at same
      split at h
      · rename_i updates
        exact .inr ⟨updates, old, mem, ⟨isHead, isOk, could.1, could.2, same.1.1, same.1.2, same.2⟩, h.symm⟩
      · exact .inl ⟨old, mem, .inl h.symm⟩
    · exact .inl ⟨old, mem, .inr h.symm⟩

/-- Where a response that a cache has after `take` comes from: the cache had it before, and has perhaps marked it as one to ask
about; a 304 without `no-store` was for it; a part or the fields of a `HEAD` were put into it; or it is the new one, and that may
be stored. -/
theorem mem_take {rules : CacheRules} {all : List Stored} {request : CacheRequest} {response : Response}
    {requestTime responseTime : Time} {hasOwn : Bool} {own : Stored}
    (h : own ∈ (take rules all request response requestTime responseTime hasOwn).1) :
    (∃ old ∈ all, own = old ∨ own = { old with isInvalid := true }) ∨
    (response.status = 304 ∧ forbidsStoring rules response = false ∧ forbidsStoringRequest request = false ∧
      ∃ old ∈ all, own = old.validated rules response.headers requestTime responseTime) ∨
    (∃ old, JoinsPart rules all request response requestTime responseTime old own) ∨
    (∃ old ∈ all, JoinsHead all request response old ∧ own = old.validated rules response.headers requestTime responseTime) ∨
    (canStore rules request response = true ∧ own = Stored.of rules request response requestTime responseTime) := by
  have read (h : (request.method == "GET".toUTF8 || request.method == "HEAD".toUTF8) = true) :
      request.method = "GET".toUTF8 ∨ request.method = "HEAD".toUTF8 := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using h
  let isRead := (request.method == "GET".toUTF8 || request.method == "HEAD".toUTF8) = true
  simp only [take] at h
  split at h
  · rename_i is304
    simp only [Bool.and_eq_true, decide_eq_true_eq] at is304
    rw [invalidate_of_read (read is304.2)] at h
    split at h
    · exact .inl ⟨own, (List.mem_filter.1 h).1, .inl rfl⟩
    · rename_i notRes
      split at h
      · exact .inl ⟨own, h, .inl rfl⟩
      · rename_i notReq
        obtain ⟨old, mem, h⟩ := List.mem_map.1 h
        split at h
        · exact .inr (.inl ⟨is304.1, Bool.eq_false_iff.2 notRes, Bool.eq_false_iff.2 notReq, old, mem, h.symm⟩)
        · exact .inl ⟨old, mem, .inl h.symm⟩
  · -- What a `HEAD` leaves, or all of them.
    have kept {own : Stored} (h : own ∈ (if (request.method == "HEAD".toUTF8 && decide (response.status = 200)) = true then
          takeHead rules (invalidate all (invalidated request response.status response.headers)) request response.headers
            requestTime responseTime (!forbidsMerging rules request response)
        else invalidate all (invalidated request response.status response.headers))) :
        (∃ old ∈ all, own = old ∨ own = { old with isInvalid := true }) ∨
          ∃ old ∈ all, JoinsHead all request response old ∧
            own = old.validated rules response.headers requestTime responseTime := by
      split at h
      · rename_i isHead
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at isHead
        rw [invalidate_of_read (.inr isHead.1)] at h
        exact (mem_takeHead isHead.1 isHead.2 h).imp_right (·.2)
      · exact .inl (mem_invalidate h)
    split at h
    · rename_i old new grown
      split at h
      · obtain ⟨other, mem, h⟩ := List.mem_map.1 h
        split at h
        · subst h
          split at grown
          · rename_i is206
            obtain ⟨is206Status, is206Read⟩ := Bool.and_eq_true_iff.mp is206
            have st : response.status = 206 := of_decide_eq_true is206Status
            have not200 : decide (response.status = 200) = false := by simp [st]
            simp only [not200, Bool.and_false, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff,
              Option.map_eq_some_iff, Prod.mk.injEq] at grown
            obtain ⟨found, first, joined, part, rfl, rfl⟩ := grown
            have memFound := List.mem_of_find?_eq_some first
            have same := List.find?_some first
            rw [invalidate_of_read (read (by simpa [isRead] using is206Read))] at memFound
            exact .inr (.inr (.inl ⟨found, memFound, read (by simpa [isRead] using is206Read), st, same, part⟩))
          · cases grown
        · rcases kept (h ▸ mem) with h | h
          · exact .inl h
          · exact .inr (.inr (.inr (.inl h)))
      · rcases kept h with h | h
        · exact .inl h
        · exact .inr (.inr (.inr (.inl h)))
    · split at h
      · rename_i allowed
        rcases List.mem_append.1 h with h | h
        · rcases kept (List.mem_filter.1 h).1 with h | h
          · exact .inl h
          · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr ⟨allowed, List.mem_singleton.1 h⟩)))
      · rcases kept h with h | h
        · exact .inl h
        · exact .inr (.inr (.inr (.inl h)))

theorem mem_take_of_forbidsMerging {rules : CacheRules} {all : List Stored} {request : CacheRequest}
    {response : Response} {requestTime responseTime : Time} {hasOwn : Bool} {own : Stored}
    (forbid : forbidsMerging rules request response = true)
    (h : own ∈ (take rules all request response requestTime responseTime hasOwn).1) :
    ∃ old ∈ all, own = old ∨ own = { old with isInvalid := true } := by
  have read (h : (request.method == "GET".toUTF8 || request.method == "HEAD".toUTF8) = true) :
      request.method = "GET".toUTF8 ∨ request.method = "HEAD".toUTF8 := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using h
  have cannotStore : canStore rules request response = false := by
    rcases Bool.or_eq_true_iff.mp forbid with req | res
    · exact canStore_of_asked req
    · exact canStore_of_forbidsStoring res
  unfold take at h
  dsimp only at h
  split at h
  · rename_i is304
    simp only [Bool.and_eq_true, decide_eq_true_eq] at is304
    rw [invalidate_of_read (read is304.2)] at h
    split at h
    · exact ⟨own, (List.mem_filter.1 h).1, .inl rfl⟩
    · rename_i notRes
      have req : forbidsStoringRequest request = true := by
        simpa [forbidsMerging, Bool.eq_false_iff.2 notRes] using forbid
      rw [ite_eq_left req] at h
      exact ⟨own, h, .inl rfl⟩
  · -- Nothing is put into what is stored: a `HEAD` can make it stale, and a part is for this request alone.
    have kept {own : Stored} (h : own ∈ (if (request.method == "HEAD".toUTF8 && decide (response.status = 200)) = true then
          takeHead rules (invalidate all (invalidated request response.status response.headers)) request response.headers
            requestTime responseTime false
        else invalidate all (invalidated request response.status response.headers))) :
        ∃ old ∈ all, own = old ∨ own = { old with isInvalid := true } := by
      split at h
      · rename_i isHead
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at isHead
        rw [invalidate_of_read (.inr isHead.1)] at h
        exact (mem_takeHead isHead.1 isHead.2 h).resolve_right (nomatch ·.1)
      · exact mem_invalidate h
    simp only [forbid, cannotStore, Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h <;> exact kept h

theorem mem_take_of_forbidsStoring {rules : CacheRules} {all : List Stored} {request : CacheRequest}
    {response : Response} {requestTime responseTime : Time} {hasOwn : Bool} {own : Stored}
    (forbid : forbidsStoring rules response = true)
    (h : own ∈ (take rules all request response requestTime responseTime hasOwn).1) :
    ∃ old ∈ all, own = old ∨ own = { old with isInvalid := true } :=
  mem_take_of_forbidsMerging (by simp [forbidsMerging, forbid]) h

theorem mem_take_of_forbidsStoringRequest {rules : CacheRules} {all : List Stored} {request : CacheRequest}
    {response : Response} {requestTime responseTime : Time} {hasOwn : Bool} {own : Stored}
    (asked : forbidsStoringRequest request = true) (notRes : forbidsStoring rules response = false)
    (h : own ∈ (take rules all request response requestTime responseTime hasOwn).1) :
    ∃ old ∈ all, own = old ∨ own = { old with isInvalid := true } :=
  mem_take_of_forbidsMerging (by simp [forbidsMerging, notRes, asked]) h

/-! ## `Cache-Control` in what is stored -/

/-- The name of the field, as names are compared. -/
def cacheControl : Bytes := lower "Cache-Control".toUTF8

/-- Leaving out fields by their names leaves all lines of a field or none. -/
theorem values_filter {fields : Fields} {keeps : Field → Bool} (name : Bytes → Bool)
    (h : ∀ own, keeps own = name (lower own.name)) :
    Fields.values (fields.filter keeps) "Cache-Control" =
      if name cacheControl then fields.values "Cache-Control" else [] := by
  have both : ∀ own : Field, (sameName own.name "Cache-Control".toUTF8 && keeps own) =
      (name cacheControl && sameName own.name "Cache-Control".toUTF8) := by
    intro own
    by_cases same : lower own.name = cacheControl
    · rw [h, same, Bool.and_comm]
    · have : sameName own.name "Cache-Control".toUTF8 = false := beq_eq_false_iff_ne.2 same
      rw [this, Bool.false_and, Bool.and_false]
  simp only [Fields.values, List.filter_filter, both]
  cases name cacheControl <;> simp

/-- Another field says nothing about this one. -/
theorem values_set {fields : Fields} (name : String) {value : Bytes}
    (other : (lower name.toUTF8 == cacheControl) = false := by decide +kernel) :
    (fields.set { name := name.toUTF8, value }).values "Cache-Control" = fields.values "Cache-Control" := by
  have not {own : Bytes} (h : lower own = lower name.toUTF8) : sameName own "Cache-Control".toUTF8 = false := by
    rw [sameName, h]; exact other
  induction fields with
  | nil => simp only [Fields.set, Fields.values, List.filter_cons, not rfl, Bool.false_eq_true, ite_false]
  | cons a more ih =>
    unfold Fields.set
    split
    · rename_i same
      have rest := values_filter (fields := more) (fun b => !(b == lower name.toUTF8)) fun _ => rfl
      rw [ite_eq_left (by rw [Bool.not_eq_true', BEq.comm]; exact other)] at rest
      simp only [Fields.values, List.filter_cons, not rfl, not (beq_iff_eq.1 same), Bool.false_eq_true, ite_false]
      exact rest
    · simp only [Fields.values, List.filter_cons] at ih ⊢
      split
      · rw [List.map_cons, List.map_cons, ih]
      · exact ih

theorem values_withDate {received : Time} {headers : Fields} :
    (withDate received headers).values "Cache-Control" = headers.values "Cache-Control" := by
  unfold withDate
  split
  · rfl
  · exact values_set "Date"

/-- What is not stored is so by its name. -/
theorem isExcepted_eq (rules : CacheRules) (headers : Fields) :
    ∃ name : Bytes → Bool, ∀ own, isExcepted rules headers own = name (lower own.name) :=
  ⟨fun name =>
    let named := (namesOf (policyOf rules.targets headers).1 "no-cache").getD [] ++
      if rules.isShared then (namesOf (policyOf rules.targets headers).1 "private").getD [] else []
    connectionFields.any (fun own => name == lower own.toUTF8) || (connectionOptions headers).contains name ||
      named.contains name ||
      ["Proxy-Authenticate", "Proxy-Authentication-Info", "Proxy-Authorization", "Trailer"].any fun own =>
        name == lower own.toUTF8,
    fun _ => rfl⟩

/-- After an update there are the lines that were stored, those of the new response, or none, and never some of both. -/
theorem values_updatedFields {rules : CacheRules} {stored new : Fields} :
    (updatedFields rules stored new).values "Cache-Control" = stored.values "Cache-Control" ∨
      (updatedFields rules stored new).values "Cache-Control" = new.values "Cache-Control" ∨
      (updatedFields rules stored new).values "Cache-Control" = [] := by
  obtain ⟨name, excepted⟩ := isExcepted_eq rules new
  unfold updatedFields
  extract_lets kept names
  have ofKept : kept.values "Cache-Control" = new.values "Cache-Control" ∨ kept.values "Cache-Control" = [] := by
    have first := values_filter (fields := new) (keeps := fun own => !isExcepted rules new own) (fun own => !name own)
      fun own => by rw [excepted]
    have second := values_filter (fields := new.filter fun own => !isExcepted rules new own)
      (keeps := fun own => !(["Content-Length", "Content-Range"] ++ []).any fun name => sameName own.name name.toUTF8)
      (fun own => !(["Content-Length", "Content-Range"] ++ []).any fun name => own == lower name.toUTF8) fun _ => rfl
    have all : kept.values "Cache-Control" = _ := second
    rw [all, first]
    split
    · split
      · exact .inl rfl
      · exact .inr rfl
    · exact .inr rfl
  have ofStored := values_filter (fields := stored) (keeps := fun own => !names.contains (lower own.name))
    (fun own => !names.contains own) fun _ => rfl
  have split_ : Fields.values (stored.filter (fun own => !names.contains (lower own.name)) ++ kept) "Cache-Control" =
      Fields.values (stored.filter fun own => !names.contains (lower own.name)) "Cache-Control" ++
        kept.values "Cache-Control" := by
    simp only [Fields.values, List.filter_append, List.map_append]
  rw [split_, ofStored]
  cases lines : kept.values "Cache-Control" with
  | nil =>
    rw [List.append_nil]
    split
    · exact .inl rfl
    · exact .inr (.inr rfl)
  | cons value more =>
    have has : names.contains cacheControl = true := by
      have mem : value ∈ kept.values "Cache-Control" := lines ▸ List.mem_cons_self
      obtain ⟨own, mem, _⟩ := List.mem_map.1 mem
      obtain ⟨mem, same⟩ := List.mem_filter.1 mem
      rw [List.contains_iff_mem, List.mem_eraseDups]
      exact List.mem_map.2 ⟨own, mem, beq_iff_eq.1 same⟩
    rw [has, Bool.not_true, ite_eq_right Bool.false_ne_true, List.nil_append, ← lines]
    rcases ofKept with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- What a cache answers has the `Cache-Control` of the stored response, a 304 and a 206 too. -/
theorem values_answer {own : Stored} {asked : CacheRequest} {now : Time} {served : Response}
    (h : answer own asked now = some served) :
    served.headers.values "Cache-Control" = own.headers.values "Cache-Control" := by
  unfold answer at h
  extract_lets version headers validators whole validators' ranges at h
  have age : headers.values "Cache-Control" = own.headers.values "Cache-Control" := values_set "Age"
  have ofWhole (h : whole = some served) : served.headers.values "Cache-Control" = own.headers.values "Cache-Control" := by
    unfold whole at h
    split at h
    · cases h
      exact age
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (values_set "Content-Length").trans age
  clear_value ranges whole
  split at h
  · cases h
    refine (values_filter (fun name => ["Content-Location", "Date", "ETag", "Vary", "Cache-Control", "Expires", "Age"].any
      fun own => name == lower own.toUTF8) fun _ => rfl).trans ?_
    rw [ite_eq_left (by decide +kernel)]
    exact age
  · exact ofWhole h
  · split at h
    · split at h
      · split at h
        · cases h
          exact (values_set "Content-Length").trans ((values_set "Content-Range").trans age)
        · cases h
      · exact ofWhole h
    · exact ofWhole h

/-! ## `no-store` in what is stored -/

/-- Fields that say `no-store` only together with `must-understand`. -/
def Permits (headers : Fields) : Prop :=
  hasDirective (directives headers) "no-store" = true → hasDirective (directives headers) "must-understand" = true

theorem Permits.of_values {a b : Fields} (own : Permits b) (h : a.values "Cache-Control" = b.values "Cache-Control") :
    Permits a := by
  simpa only [Permits, directives, Fields.members, h] using own

theorem Permits.of_none {a : Fields} (h : a.values "Cache-Control" = []) : Permits a := by
  simp only [Permits, directives, Fields.members, h, hasDirective, List.flatMap_nil, List.map_nil, List.any_nil]
  exact nofun

theorem Permits.filter {fields : Fields} {keeps : Field → Bool} (own : Permits fields) (name : Bytes → Bool)
    (h : ∀ own, keeps own = name (lower own.name)) : Permits (fields.filter keeps) := by
  have := values_filter (fields := fields) name h
  split at this
  · exact own.of_values this
  · exact .of_none this

theorem Permits.of_forbidsStoring {rules : CacheRules} {response : Response} (browser : rules.targets = [])
    (h : forbidsStoring rules response = false) : Permits response.headers := by
  intro has
  have policy : (policyOf rules.targets response.headers).1 = directives response.headers := by rw [browser]; rfl
  simp only [forbidsStoring, policy, has, Bool.true_and, Bool.not_eq_false', Bool.and_eq_true] at h
  exact h.1

theorem Permits.updatedFields {rules : CacheRules} {stored new : Fields} (own : Permits stored) (other : Permits new) :
    Permits (updatedFields rules stored new) := by
  rcases values_updatedFields (rules := rules) (stored := stored) (new := new) with h | h | h
  · exact own.of_values h
  · exact other.of_values h
  · exact .of_none h

theorem Permits.refreshed {rules : CacheRules} {stored new : Fields} {received : Time} (own : Permits stored)
    (other : Permits new) : Permits (Http.updatedFields rules (stored.without ["Age"]) (withDate received new)) :=
  .updatedFields (own.filter (fun own => !["Age"].any fun name => own == lower name.toUTF8) fun _ => rfl)
    (other.of_values values_withDate)

theorem Permits.of {rules : CacheRules} {request : CacheRequest} {response : Response} {requestTime responseTime : Time}
    (h : Permits response.headers) : Permits (Stored.of rules request response requestTime responseTime).headers := by
  obtain ⟨name, excepted⟩ := isExcepted_eq rules response.headers
  refine Permits.of_values ?_ values_withDate
  exact h.filter (fun own => !name own && !(decide (response.status = 206) && own == lower "Content-Range".toUTF8))
    fun own => by rw [excepted]; rfl

theorem Permits.withPart {rules : CacheRules} {response : Response} {requestTime responseTime : Time} {old new : Stored}
    (own : Permits old.headers) (other : Permits response.headers)
    (h : old.withPart rules response requestTime responseTime = some new) : Permits new.headers := by
  simp only [Stored.withPart, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  have refreshed := own.refreshed (rules := rules) (received := responseTime) other
  split at h
  · cases h
    exact refreshed.of_values (values_set "Content-Length")
  · cases h
    exact refreshed

/-- Nothing that a cache of a browser has says `no-store`, but with `must-understand`. -/
theorem Built.permits {rules : CacheRules} {all : List Stored} (browser : rules.targets = []) (h : Built rules all) :
    ∀ own ∈ all, Permits own.headers := by
  induction h with
  | empty => exact nofun
  | take all before request response requestTime responseTime hasOwn ih =>
    intro own mem
    by_cases forbid : forbidsMerging rules request response = true
    · rcases mem_take_of_forbidsMerging forbid mem with ⟨old, was, rfl | rfl⟩
      · exact ih _ was
      · exact ih old was
    · have notStore : forbidsStoring rules response = false :=
        Bool.eq_false_iff.2 fun res => absurd forbid (by simp [forbidsMerging, res])
      have merged (h : Merges rules all request response requestTime responseTime) : Permits response.headers :=
        .of_forbidsStoring browser notStore
      rcases mem_take mem with ⟨old, was, rfl | rfl⟩ | ⟨_, res, req, old, was, rfl⟩ | ⟨old, joins⟩ |
          ⟨old, was, joins, rfl⟩ | ⟨allowed, rfl⟩
      · exact ih _ was
      · exact ih old was
      · exact (ih _ was).refreshed (.of_forbidsStoring browser res)
      · exact (ih _ joins.1).withPart (merged (.inl ⟨old, own, joins⟩)) joins.2.2.2.2
      · exact (ih _ was).refreshed (merged (.inr ⟨old, joins⟩))
      · refine .of (.of_forbidsStoring browser (Bool.eq_false_iff.2 fun forbids => ?_))
        rw [canStore_of_forbidsStoring forbids] at allowed
        cases allowed
  | push before request response now h ih =>
    intro own mem
    rcases List.mem_cons.1 mem with rfl | mem
    · unfold storePushed at h
      split at h
      · rename_i allowed
        cases h
        refine .of (.of_forbidsStoring browser (Bool.eq_false_iff.2 fun forbids => ?_))
        rw [canStore_of_forbidsStoring forbids] at allowed
        cases allowed
      · cases h
    · exact ih _ mem
  | lose before h ih => exact fun own mem => ih _ (h _ mem)

end Net.Http

namespace Net

open Net.Http

/-- spec 069 FR23: a response with `no-store` is never stored and never served from the cache (RFC 9111, 3 and 5.2.2.5). For
every kind of cache, every content of it, every request and every such response:

* it may not be stored, whether it was asked for or pushed;
* each response that the cache has afterwards is one that it had before, at most marked as one to ask about;
* and each answer that it gives from then on, in whichever way (`Serves`), to whatever request and at whatever time, is what one
  of the responses says that it had before: nothing of the one with `no-store` is in it.

-/
theorem no_store_never_reused {rules : CacheRules} {all : List Stored} {request : CacheRequest} {response : Response}
    {requestTime responseTime : Time} {hasOwn : Bool} (noStore : forbidsStoring rules response = true) :
    canStore rules request response = false ∧
    (∀ now, storePushed rules request response now = none) ∧
    (∀ own ∈ (take rules all request response requestTime responseTime hasOwn).1,
      ∃ old ∈ all, own = old ∨ own = { old with isInvalid := true }) ∧
    ∀ asked now served, Serves rules (take rules all request response requestTime responseTime hasOwn).1 asked now served →
      ∃ old ∈ all, answer old asked now = some served := by
  have never := canStore_of_forbidsStoring (request := request) noStore
  have kept : ∀ own ∈ (take rules all request response requestTime responseTime hasOwn).1,
      ∃ old ∈ all, own = old ∨ own = { old with isInvalid := true } := by
    intro own mem
    exact mem_take_of_forbidsStoring noStore mem
  refine ⟨never, fun now => by simp only [storePushed, never, Bool.false_eq_true, ite_false], kept, ?_⟩
  intro asked now served serves
  obtain ⟨own, mem, answered⟩ := serves.stored
  obtain ⟨old, was, rfl | rfl⟩ := kept own mem
  · exact ⟨_, was, answered⟩
  · exact ⟨old, was, answered⟩

/-- spec 069 FR23: whatever a cache of a browser has seen since it was empty, no answer that it gives says `no-store`, unless with
`must-understand` (RFC 9111, 5.2.2.3). -/
theorem no_store_never_served {rules : CacheRules} {all : List Stored} {asked : CacheRequest} {now : Time} {served : Response}
    (browser : rules.targets = []) (built : Built rules all) (serves : Serves rules all asked now served)
    (noStore : hasDirective (directives served.headers) "no-store" = true) :
    hasDirective (directives served.headers) "must-understand" = true := by
  obtain ⟨own, mem, answered⟩ := serves.stored
  exact (built.permits browser own mem).of_values (values_answer answered) noStore

end Net
