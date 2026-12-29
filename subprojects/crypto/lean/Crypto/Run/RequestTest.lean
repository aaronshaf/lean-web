import Crypto.Run.Request

/-!
# What the runner takes

A request that asks for what it does not have is refused.
-/

namespace Crypto.Run.RequestTest

open Protocol (Json)

/-- spec 063 FR15: a request counts at most as many bits of a message as it has. An algorithm would take bytes that are not there. -/
theorem lengths_are_in_the_message :
    let bits (request : Json) := (Request.lengthOf request (zeros 2)).toOption
    let first (n : Nat) := Json.obj [("length", .num n)]
    bits (.obj []) = some 16 ∧ bits (first 0) = some 0 ∧ bits (first 9) = some 9 ∧ bits (first 16) = some 16 ∧ bits (first 17) = none := by
  decide +kernel

end Crypto.Run.RequestTest
