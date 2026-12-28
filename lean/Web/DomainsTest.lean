import Web.Domains

/-!
# Tests of ToASCII

Named domains, computed by the kernel.
-/

namespace Web.DomainsTest

open Domains

/-- The code points of an ASCII string. -/
def codes (s : String) : List Nat := s.toList.map (·.toNat)

def isDomain : Result → Bool
  | .domain _ => true
  | _ => false

/-- A domain of three labels of 63 letters and one of `n`: 192 code points and `n`. -/
def long (n : Nat) : String :=
  let label (n : Nat) := String.ofList (.replicate n 'a')
  ".".intercalate [label 63, label 63, label 63, label n]

/-- spec 020 FR10: ToASCII with all three flags, as Unicode's IdnaTestV2.txt has it (version 17.0.0): every row with a domain in ASCII
without “xn--”, but for six that are about the length of a domain (`length_of_domains`). -/
theorem strict_domains :
    let strict (s : String) := toASCII true true true (codes s)
    ["fass.de", "ab", "a1.com", "ascii", "unicode.org", "j", "1.2h", "f"].all (fun s => strict s = .domain (codes s)) = true ∧
      [("www.eXample.cOm", "www.example.com"), ("A0", "a0"), ("0A", "0a")].all
        (fun (s, t) => strict s = .domain (codes t)) = true ∧
      ["", ".", "a.b.c.d.", "a.b..-q--a-.e", "a..c", "a.-b.", "a.b-.c", "a.-.c", "a.bc--de.f", "a..b", "$", "(4).four",
        "-.", ".j", "..", "-..", ".f"].all (fun s => strict s = .failure) = true := by decide +kernel

/-- spec 020 FR10: “The length of the domain name, excluding the root label and its dot, is from 1 to 253. The length of each label is
from 1 to 63.” (UTS #46 §4.2, step 4) -/
theorem length_of_domains :
    let strict (s : String) := toASCII true true true (codes s)
    isDomain (strict (String.ofList (.replicate 63 'a'))) = true ∧ strict (String.ofList (.replicate 64 'a')) = .failure ∧
      isDomain (strict (long 61)) = true ∧ strict (long 62) = .failure := by decide +kernel

/-- spec 020 FR10: what needs Unicode's tables or Punycode is not answered, whatever the flags are. -/
theorem other_domains_stop :
    ["bücher.de", "xn--bcher-kva.de", "a.XN--b"].all (fun s => [true, false].all fun f =>
      toASCII f f f (codes s) = .unsupported) = true := by decide +kernel

end Web.DomainsTest
