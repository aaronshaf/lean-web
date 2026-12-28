import Crypto.Hash.Sha3

/-!
# Sampling from the output of SHAKE

FIPS 203 (Algorithm 7) and FIPS 204 (Algorithms 29 to 31) read the output of SHAKE a few bytes at a time and leave out those that are
too large, until there are enough numbers. Here the output comes in blocks of the state, one permutation after the other, as SHAKE makes
them. Both texts ask not to bound these loops if at all possible (FIPS 203, Appendix B; FIPS 204, Appendix C), so the bound is 2^64
blocks, which no computation reaches.
-/

namespace Crypto.Lattice

/-- The state after all of a string is absorbed: SHAKE128 has a `rate` of 168 bytes, and SHAKE256 of 136 (FIPS 202, 6.2). -/
def absorbed (rate : Nat) (B : ByteArray) : Sha3.State :=
  let padded := Sha3.pad rate B (8 * B.size) .xof
  Sha3.absorbAll padded rate (padded.size / rate) 0 .zero

/-- What `step` makes of one block after the other, from `s` on, until `done` has a result. -/
def squeezeUntil {σ α : Type} (rate : Nat) (step : ByteArray → σ → σ) (done : σ → Option α) : (fuel : Nat) → Sha3.State → σ → Option α
  | 0, _, _ => none
  | fuel + 1, state, s =>
    let s := step (state.bytes.extract 0 rate) s
    match done s with
    | some result => some result
    | none => squeezeUntil rate step done fuel (Sha3.permute state) s

/-- The same for the output of SHAKE of a string. -/
def sample {σ α : Type} (rate : Nat) (B : ByteArray) (step : ByteArray → σ → σ) (done : σ → Option α) (s : σ) : Option α :=
  squeezeUntil rate step done (2 ^ 64) (absorbed rate B) s

/-- The results for 0 to n - 1, when there is one for each. -/
def all? {α : Type} : {n : Nat} → (Fin n → Option α) → Option (Vector α n)
  | 0, _ => some #v[]
  | _ + 1, f => (all? fun i => f i.castSucc).bind fun v => (f (Fin.last _)).map v.push

theorem all?_spec {α : Type} {n : Nat} {f : Fin n → Option α} {v : Vector α n} (h : all? f = some v) (i : Nat) (hi : i < n) :
    f ⟨i, hi⟩ = some v[i] := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [all?] at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    by_cases last : i = n
    · subst last
      rw [Vector.getElem_push_eq]
      exact hx
    · have := ih hw i (by omega)
      rw [Vector.getElem_push_lt (by omega)]
      exact this

end Crypto.Lattice
