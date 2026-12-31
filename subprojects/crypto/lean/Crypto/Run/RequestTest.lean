import Crypto.Run.Asn1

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

/-- What is answered to an operation of ASN.1, as it is printed. -/
def said (op : String) (fields : List (String × Json)) : Option String := do
  let (_, run) ← Notation.operations.find? (·.1 == op)
  return String.ofList (← (run (.obj fields)).toOption).print

def modules (body : String) : String × Json := ("modules", .arr [.str s!"M DEFINITIONS AUTOMATIC TAGS ::= BEGIN {body} END"])

/-- spec 063 FR8: who asks by a request gets the clause that a module is against, a value with its octets, what octets say, and what a type is, each with an answer on the other side. -/
def asn1_by_requests : Bool :=
  let two := modules "One ::= SEQUENCE { a INTEGER, ... } Two ::= SEQUENCE { a INTEGER, ..., b BOOLEAN } two Two ::= { a 7, b TRUE }"
  let of (own : (List (String × String))) : List (String × Json) := ("module", .str "M") :: own.map fun (name, text) => (name, .str text)
  let digits := modules "Digits ::= NumericString letters IA5String ::= \"abc\" number IA5String ::= \"123\""
  said "asn1 check" [modules "A ::= INTEGER (1..5) a A ::= 5"] == some "{\"wrong\":[],\"unknown encodings\":[]}" &&
  said "asn1 check" [modules "A ::= INTEGER (1..5) a A ::= 7"] ==
    some "{\"wrong\":[{\"rule\":\"16.2\",\"what\":\"M.a: the value is not one of its type\"}],\"unknown encodings\":[]}" &&
  said "asn1 value" (two :: of [("value", "two"), ("rules", "DER")]) == some "{\"value\":{\"a\":7,\"b\":true},\"belongs\":true,\"octets\":\"30068001078101ff\"}" &&
  -- What a name stands for is asked for as another type: it has to be one of its values, too (X.680, C.6.1).
  said "asn1 value" (digits :: of [("value", "number"), ("type", "Digits"), ("rules", "DER")]) == some "{\"value\":\"123\",\"belongs\":true,\"octets\":\"1203313233\"}" &&
  said "asn1 value" (digits :: of [("value", "letters"), ("type", "Digits"), ("rules", "DER")]) == some "{\"rule\":\"C.6.1\",\"what\":\"`letters` is no value of this type\"}" &&
  said "asn1 read" (two :: of [("type", "Two"), ("rules", "DER"), ("octets", "30068001078101ff")]) == some "{\"value\":{\"a\":7,\"b\":true}}" &&
  said "asn1 read" (two :: of [("type", "Two"), ("rules", "DER"), ("octets", "3006800107810101")]) ==
    some "{\"rule\":\"X.690, 11.1\",\"what\":\"TRUE is not FF\"}" &&
  said "asn1 read" (two :: of [("type", "Two"), ("rules", "BER"), ("octets", "3006800107810101")]) == some "{\"value\":{\"a\":7,\"b\":true}}" &&
  said "asn1 relay" (two :: of [("value", "two"), ("through", "One"), ("rules", "DER")]) == some "{\"value\":{\"a\":7,\"b\":true},\"same\":true,\"extends\":true}" &&
  said "asn1 type" [two, ("reference", .str "@M.Two.b")] == some "{\"notation\":\"BooleanType\",\"tags\":[[\"\",1]],\"extensible\":false}" &&
  said "asn1 type" [two, ("reference", .str "@M.Two.c")] == some "{\"rule\":\"15.8\",\"what\":\"`c` is no component\"}" &&
  said "asn1 xml string" [("text", .str "a<b--"), ("in a module", .bool true)] == some "{\"xml\":\"a&lt;b-&#45;\"}" &&
  said "asn1 xml string" [("text", .str "a<b--")] == some "{\"xml\":\"a&lt;b--\"}"

#guard asn1_by_requests

end Crypto.Run.RequestTest
