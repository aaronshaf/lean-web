/-!
# What a decoder gives

The same three parts for each codec and each container (spec 068, Terms): the output so far, the input that was used, and how it ended. The output before
an error is kept, for what a browser shows of a damaged file.
-/

namespace Codecs

/-- How a decoder ended. -/
inductive End (ε : Type) where
  | done
  /-- The input ends in the middle of something. -/
  | needsInput
  /-- What the text does not accept, or gives no meaning. -/
  | error (e : ε)
  /-- A limit that the caller set, by its name (spec 011 FR8). -/
  | limit (name : String)
  /-- Something of the text that is not here. -/
  | unsupported (what : String)
deriving Repr, DecidableEq, Inhabited

structure Decoded (α ε : Type) where
  output : α
  /-- How many bytes of the input were used. -/
  used : Nat
  ended : End ε
deriving Repr, Inhabited

end Codecs
