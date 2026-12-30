import Net.Gen.Examples.Rfc9651
import Net.Http.Structured

/-!
# Tests of structured fields

The examples that RFC 9651 prints, each read and written again, and what it says of values that are wrong, with their order and
with their signs.
-/

namespace Net.Test.StructuredFields

open Net.Structured

/-- What a text says, written again. -/
def again (kind : Kind) (own : String) : Option String := do
  let some bytes ← write (← read kind own.toUTF8) | none
  String.fromUTF8? bytes

/-- spec 069 FR2, FR5: every list, dictionary and item that RFC 9651 prints is read, and written as it stands there but for what
4.1 says to leave out: a space behind a semicolon, and the value of what is true. -/
def examples_of_rfc9651 : Bool :=
  let same (own : String) : String := own.replace "; " ";"
  Examples.Rfc9651.lists.all (fun own => again .list own == some (same own)) &&
    Examples.Rfc9651.dictionaries.all (fun own => again .dictionary own == some (same own)) &&
    Examples.Rfc9651.items.all fun own => again .item own == some (same own)

#guard examples_of_rfc9651

/-- spec 069 FR1, FR5: numbers with zeros before and behind them (RFC 9651, 4.2.4), base 64 without its end (4.2.7), a key that
comes twice (4.2.3.2), and spaces around all (4.2). -/
def leniencies_of_rfc9651 : Bool :=
  let item := again .item
  item "0002.50" == some "2.5" && item "-0" == some "0" && item ":aGVsbG8:" == some ":aGVsbG8=:" &&
    item "a;b;c=1;b=2" == some "a;b=2;c=1" && item "  a  " == some "a" &&
    again .list "a ,\tb" == some "a, b" && again .list "" == none && again .list "(a  b );q" == some "(a b);q" &&
      again .dictionary "a=1, b, a=2" == some "a=2, b"

#guard leniencies_of_rfc9651

/-- spec 069 FR1, FR5: what is no value: a sign that is escaped although it need not be (4.2.5), an escape in capitals and one
that is no UTF-8 (4.2.10), another letter than 0 or 1 (4.2.8), numbers without digits, or with too many (4.2.4), a date with a
fraction (4.2.9), a tab behind an item (4.2), a comma at the end (4.2.1), and a list that nobody ends (4.2.1.2). -/
def faults_of_rfc9651 : Bool :=
  ["\"a\\b\"", "%\"%C3%BC\"", "%\"%c3\"", "?2", "-", "1.", "1.1234", "1234567890123.1", "1234567890123456", "@1.0", "a\t",
    "\"a", ":a=b:", "a b", "1;A"].all (fun own => again .item own == none) &&
    ["a, ", "(a b", "a b", "(a,b)"].all (fun own => again .list own == none) &&
      ["1a=1", "a=", "a,", "A=1"].all fun own => again .dictionary own == none

#guard faults_of_rfc9651

/-- spec 069 FR2, FR5: decimals are rounded to three digits, and to the even one when both are as near (RFC 9651, 4.1.5);
integers and decimals that have too many digits are not written (4.1.4 and 4.1.5). -/
def rounding_of_rfc9651 : Bool :=
  let written (own : Bare) : Option (Option String) := (write (.item { bare := own })).map fun bytes =>
    bytes.bind String.fromUTF8?
  written (.decimal (mkRat 10005 10000)) == some (some "1.0") &&
    written (.decimal (mkRat 10015 10000)) == some (some "1.002") && written (.decimal (mkRat (-1) 2)) == some (some "-0.5") &&
    written (.integer 999999999999999) == some (some "999999999999999") && written (.integer 1000000000000000) == none &&
      written (.decimal 1000000000000) == none

#guard rounding_of_rfc9651

end Net.Test.StructuredFields
