import Pdf.Function.Evaluation
import Pdf.Gen.Data.Graphics
import Pdf.Gen.Data.Operators

/-!
# Cases of functions (ISO 32000-2, 7.10)
-/

namespace Pdf.FunctionTest

/-! ## Programs (7.10.5) -/

open Calculator in
/-- What a program leaves on the stack, the last item at the end, or why it fails; nothing where it is no program. -/
def ran (program : String) (inputs : List Rat := []) : Option (Except FunctionFailure (List Calculator.Item)) :=
  (Calculator.program program.toUTF8).toOption.map fun program =>
    (Calculator.runAll program (inputs.reverse.map Item.real)).map List.reverse

/-- Whether a program leaves these items. -/
def leaves (program : String) (items : List Calculator.Item) : Bool :=
  match ran s!"\{{program}}" with
  | some (.ok found) => found = items
  | _ => false

def failsWith (program : String) (failure : FunctionFailure) : Bool :=
  match ran s!"\{{program}}" with
  | some (.error found) => found = failure
  | _ => false

private def i (n : Int) : Calculator.Item := .integer n
private def r (x : Rat) : Calculator.Item := .real x
private def t : Calculator.Item := .boolean true
private def f : Calculator.Item := .boolean false

/-- Each operator with what it leaves. Many are the examples of the PostScript Language Reference, third edition, §8.2. -/
def cases : List (String × List Calculator.Item) := [
  ("4.5 abs", [r (9 / 2)]), ("-3 abs", [i 3]), ("0 abs", [i 0]), ("-2147483648 abs", [r (2 ^ 31)]), ("3 4 add", [i 7]),
  ("9.9 1.1 add", [r 11]), ("2147483647 1 add", [r (2 ^ 31)]), ("2147483647 1 sub", [i 2147483646]), ("1 2.5 sub", [r (-3 / 2)]),
  ("65536 65536 mul", [r (2 ^ 32)]), ("3 -4 mul", [i (-12)]), ("3 2 div", [r (3 / 2)]), ("4 2 div", [r 2]), ("3 2 idiv", [i 1]),
  ("4 2 idiv", [i 2]), ("-5 2 idiv", [i (-2)]), ("5 3 mod", [i 2]), ("5 2 mod", [i 1]), ("-5 3 mod", [i (-2)]), ("5 -3 mod", [i 2]),
  ("4.5 neg", [r (-9 / 2)]), ("-3 neg", [i 3]), ("-2147483648 neg", [r (2 ^ 31)]), ("3.2 ceiling", [r 4]), ("-4.8 ceiling", [r (-4)]),
  ("99 ceiling", [i 99]), ("3.2 floor", [r 3]), ("-4.8 floor", [r (-5)]), ("99 floor", [i 99]), ("3.2 round", [r 3]), ("6.5 round", [r 7]),
  ("-4.8 round", [r (-5)]), ("-6.5 round", [r (-6)]), ("99 round", [i 99]), ("3.2 truncate", [r 3]), ("-4.8 truncate", [r (-4)]),
  ("99 truncate", [i 99]), ("2.25 sqrt", [r (3 / 2)]), ("0 sqrt", [r 0]), ("0 sin", [r 0]), ("30 sin", [r (1 / 2)]), ("-90 sin", [r (-1)]),
  ("750 sin", [r (1 / 2)]), ("0 cos", [r 1]), ("90 cos", [r 0]), ("120 cos", [r (-1 / 2)]), ("0 1 atan", [r 0]), ("1 0 atan", [r 90]),
  ("-100 0 atan", [r 270]), ("4 4 atan", [r 45]), ("4 -4 atan", [r 135]), ("0 -2 atan", [r 180]), ("9 0.5 exp", [r 3]),
  ("-9 -1 exp", [r (-1 / 9)]), ("0 0 exp", [r 1]), ("8 2 3 div exp", [r 4]), ("10 log", [r 1]), ("100 log", [r 2]), ("0.001 log", [r (-3)]),
  ("1 ln", [r 0]), ("47.8 cvi", [i 47]), ("-47.8 cvi", [i (-47)]), ("520.9 cvi", [i 520]), ("7 cvr", [r 7]), ("4.0 4 eq", [t]),
  ("true 1 eq", [f]), ("4 4 ne", [f]), ("1 2 gt", [f]), ("4.2 4 ge", [t]), ("4 4 ge", [t]), ("1 1.5 lt", [t]), ("2 2 le", [t]),
  ("true true and", [t]), ("true false and", [f]), ("99 1 and", [i 1]), ("52 7 and", [i 4]), ("true false or", [t]), ("17 5 or", [i 21]),
  ("true true xor", [f]), ("7 3 xor", [i 4]), ("12 3 xor", [i 15]), ("-1 0 xor", [i (-1)]), ("true not", [f]), ("52 not", [i (-53)]),
  ("7 3 bitshift", [i 56]), ("142 -3 bitshift", [i 17]), ("1 31 bitshift", [i (-2147483648)]), ("-1 -31 bitshift", [i 1]),
      ("1 32 bitshift", [i 0]),
  ("true", [t]), ("false", [f]), ("1 2 3 pop", [i 1, i 2]), ("1 2 exch", [i 2, i 1]), ("1 dup", [i 1, i 1]),
      ("1 2 3 2 copy", [i 1, i 2, i 3, i 2, i 3]),
  ("1 2 3 0 copy", [i 1, i 2, i 3]), ("1 2 3 4 0 index", [i 1, i 2, i 3, i 4, i 4]), ("1 2 3 4 3 index", [i 1, i 2, i 3, i 4, i 1]),
  ("1 2 3 3 -1 roll", [i 2, i 3, i 1]), ("1 2 3 3 1 roll", [i 3, i 1, i 2]), ("1 2 3 3 0 roll", [i 1, i 2, i 3]),
      ("1 2 3 2 5 roll", [i 1, i 3, i 2]),
  ("1 0 0 roll", [i 1]), ("3 4 lt {5} if", [i 5]), ("4 3 lt {5} if", []), ("4 3 lt {1} {2} ifelse", [i 2]),
      ("true {true {7} if} {8} ifelse 9", [i 7, i 9]),
  -- A comment, white space of each kind, and numbers in each way that PDF has.
  ("1%}\n+2\t.5\r-6. ", [i 1, i 2, r (1 / 2), r (-6)]), ("2147483648", [r (2 ^ 31)])]

/-- spec 070 FR9: every operator of table 42, by PostScript's own examples and at the ends of its ranges (annex B). -/
def every_operator_is_computed : Bool :=
  let all := Gen.arithmeticOperators ++ Gen.relationalOperators ++ Gen.conditionalOperators ++ Gen.stackOperators
  cases.all (fun (program, items) => leaves program items) && all.length = 42
    && all.all fun operator => cases.any fun (program, _) => (program.splitOn " ").contains operator.name
#guard every_operator_is_computed

/-- spec 070 FR9: what an operator can't do is said by the name that PostScript has for it. -/
def programs_fail_by_name : Bool :=
  [("add", .stackUnderflow), ("1 add", .stackUnderflow), ("true 1 add", .typeCheck), ("1.0 2 idiv", .typeCheck),
      ("1 0 idiv", .undefinedResult),
    ("-2147483648 -1 idiv", .undefinedResult), ("1 0 div", .undefinedResult), ("5 0 mod", .undefinedResult), ("-1 sqrt", .rangeCheck),
    ("0 ln", .rangeCheck), ("-1 log", .rangeCheck), ("0 0 atan", .undefinedResult), ("-8 0.5 exp", .undefinedResult),
        ("0 -1 exp", .undefinedResult),
    ("10 1000000 exp", .undefinedResult), ("2147483648 cvi", .rangeCheck), ("true cvi", .typeCheck), ("1 true and", .typeCheck),
    ("1.0 not", .typeCheck), ("1 1.0 bitshift", .typeCheck), ("1 -1 copy", .rangeCheck), ("1 2 copy", .stackUnderflow),
        ("1 1 index", .stackUnderflow),
    ("1 1.0 index", .typeCheck), ("1 -1 1 roll", .rangeCheck), ("1 2 1 roll", .stackUnderflow), ("1 {2} if", .typeCheck),
        ("{2} if", .stackUnderflow),
    ("pop", .stackUnderflow), ("true true lt", .typeCheck)].all (fun (program, failure) => failsWith program failure)
    -- The stack has room for 100 items, and no more.
    && leaves (String.join (List.replicate 100 "1 ")) (List.replicate 100 (i 1))
    && failsWith (String.join (List.replicate 101 "1 ")) .stackOverflow
#guard programs_fail_by_name

/-- spec 070 FR9: what is no program: without its braces, with one too many, with a word that is no operator, and with an expression that
nothing takes (7.10.5.2). -/
def other_programs_are_refused : Bool :=
  ["", "1", "{1", "{1}}", "{1} 2", "{moveto}", "{1 {2}}", "{true {1} 2 if}", "{true {1} ifelse}", "{true {1} {2} if}", "{if}", "{/a}",
      "{(a)}",
    "{16#FF}", "{1e3}"].all (fun program => (ran program).isNone)
    && (ran "%a\n { } %b").isSome
        && (ran ("{" ++ String.join (List.replicate 255 "true {") ++ String.join (List.replicate 255 "} if ") ++ "}")).isSome
#guard other_programs_are_refused

/-- Whether two numbers differ by less than a millionth of a millionth of one. -/
def isNear (a b : Rat) : Bool := (if a < b then b - a else a - b) < 1 / 10 ^ 12

/-- spec 070 FR9: the examples of PostScript whose results are rounded, and functions that undo each other. -/
def numbers_are_close : Bool :=
  let near (program : String) (x : Rat) (atMost : Rat) : Bool := match ran s!"\{{program}}" with
    | some (.ok [.real y]) => (if x < y then y - x else x - y) ≤ atMost
    | _ => false
  near "10 ln" (230259 / 100000) (1 / 200000) && near "100 ln" (460517 / 100000) (1 / 200000) && near "2 sqrt dup mul" 2 (1 / 10 ^ 60)
    && near "20 sin 70 cos sub" 0 (1 / 10 ^ 60) && near "20 sin dup mul 20 cos dup mul add" 1 (1 / 10 ^ 60)
    && near "50 sin 50 cos atan" 50 (1 / 10 ^ 60) && near "-50 sin -50 cos atan" 310 (1 / 10 ^ 60)
        && near "3 7 exp ln 3 ln div" 7 (1 / 10 ^ 60)
    && near "10 0.3 exp log" (3 / 10) (1 / 10 ^ 60) && near "2 log 10 exch exp" 2 (1 / 10 ^ 60)
        && near "1000000.5 sin 280.5 sin sub" 0 (1 / 10 ^ 60)
#guard numbers_are_close

/-! ## The four types -/

/-- A function that an object is, with others beside it. -/
def function? (object : Object) (others : List (Nat × Object) := []) : Option Function :=
  (Function.read { version := ⟨2, 0⟩, objects := .of others } object).toOption

def numbers (all : List Rat) : Object := .array (all.map fun x => if x.den = 1 then .integer x.num else .real x)

def of (kind : Int) (entries : Dictionary) (data : Option ByteArray := none) : Object :=
  let entries := ("FunctionType", .integer kind) :: entries
  match data with
  | some data => .stream entries data
  | none => .dictionary entries

/-- What a function gives. -/
def gives (function : Option Function) (inputs : List Rat) : Option (List Rat) := function.bind fun function =>
  (function.values inputs).toOption

/-- spec 070 FR9: a sampled function with two inputs and with two outputs (7.10.2): the first input varies fastest, what is between samples
is on a line in each dimension, and samples of any size stand one behind the other. -/
def samples_are_interpolated : Bool :=
  let square := function? (of 0 [("Domain", numbers [-1, 1, -1, 1]), ("Range", numbers [-1, 1]), ("Size", numbers [2, 3]),
    ("BitsPerSample", .integer 4), ("Decode", numbers [0, 15])] (some ⟨#[0x01, 0x23, 0x45]⟩))
  let clipped := function? (of 0 [("Domain", numbers [-1, 1, -1, 1]), ("Range", numbers [0, 9]), ("Size", numbers [2, 3]),
    ("BitsPerSample", .integer 4), ("Decode", numbers [0, 15])] (some ⟨#[0x01, 0x23, 0x45]⟩))
  let pairs :=
    function? (of 0 [("Domain", numbers [0, 1]), ("Range", numbers [0, 1, 0, 4095]), ("Size", numbers [3]), ("BitsPerSample", .integer 12),
    ("Encode", numbers [2, 0]), ("Decode", numbers [0, 1, 0, 4095])] (some ⟨#[0x00, 0x00, 0x01, 0xFF, 0xF0, 0x02, 0x00, 0x00, 0x03]⟩))
  gives clipped [-1, -1] = some [0] && gives clipped [1, -1] = some [1] && gives clipped [-1, 0] = some [2]
      && gives clipped [1, 1] = some [5]
    && gives clipped [0, 0] = some [5 / 2] && gives clipped [0, 1 / 2] = some [7 / 2] && gives clipped [9, 1 / 4] = some [7 / 2]
    && gives square [1, 1] = some [1] && gives pairs [0] = some [0, 3] && gives pairs [1 / 2] = some [1, 2]
        && gives pairs [3 / 4] = some [1 / 2, 3 / 2]
    && gives pairs [1] = some [0, 1] && gives pairs [] = none
#guard samples_are_interpolated

/-- spec 070 FR9: the third example of 7.10.2, where `Decode` makes a sample the middle of the range; and a dimension with a single
sample. -/
def decoding_and_single_samples : Bool :=
  let middle :=
    function? (of 0 [("Domain", numbers [0, 14]), ("Range", numbers [-1, 1]), ("Size", numbers [15]), ("BitsPerSample", .integer 4),
    ("Decode", numbers [-1, 8 / 7])] (some ⟨#[0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xE0]⟩))
  let one :=
    function? (of 0 [("Domain", numbers [0, 1, 0, 1]), ("Range", numbers [0, 255]), ("Size", numbers [1, 2]), ("BitsPerSample", .integer 8)]
    (some ⟨#[10, 20]⟩))
  gives middle [7] = some [0] && gives middle [0] = some [-1] && gives middle [14] = some [1] && gives one [1 / 3, 1] = some [20]
    && gives one [1, 1 / 2] = some [15]
#guard decoding_and_single_samples

/-- spec 070 FR9: a sample of 4 bits through the two `Decode` arrays of Figure 8: from -1 to 1 the 0 lies between 7 and 8, and with the end
that lies a little higher it is the 7. -/
def decode_of_figure : Bool :=
  let at' (last x : Rat) : Rat := Function.interpolate x (0, 15) (-1, last)
  at' 1 0 == -1 && at' 1 15 == 1 && at' 1 7 < 0 && 0 < at' 1 8 && at' (8 / 7) 7 == 0 && at' (8 / 7) 14 == 1

#guard decode_of_figure

/-- spec 070 FR9: an exponential function (7.10.3), with the numbers that hold without `C0` and `C1`, and what its domain can't have. -/
def exponential_functions : Bool :=
  let of (entries : Dictionary) := function? (of 2 entries)
  let colors := of [("Domain", numbers [0, 1]), ("C0", numbers [1, 0]), ("C1", numbers [0, 1]), ("N", .integer 2)]
  let root := of [("Domain", numbers [0, 4]), ("Range", numbers [0, 3 / 2]), ("N", .real (1 / 2))]
  gives colors [1 / 2] = some [3 / 4, 1 / 4] && gives colors [7] = some [0, 1] && gives root [1 / 4] = some [1 / 2]
      && gives root [4] = some [3 / 2]
    && gives (of [("Domain", numbers [-1, 1]), ("N", .integer 1)]) [-1] = some [-1]
    && (of [("Domain", numbers [-1, 1]), ("N", .real (1 / 2))]).isNone && (of [("Domain", numbers [0, 1]), ("N", .integer (-1))]).isNone
    && (of [("Domain", numbers [0, 1]), ("C0", numbers [1]), ("C1", numbers [1, 2]), ("N", .integer 1)]).isNone
#guard exponential_functions

/-- spec 070 FR9: a stitching function (7.10.4): which part has the bounds, one that is as long as nothing, the second example, and what is
none. -/
def stitching_functions : Bool :=
  let part (first last : Rat) : Object := of 2 [("Domain", numbers [0, 1]), ("C0", numbers [first]), ("C1", numbers [last]),
      ("N", .integer 1)]
  let of (domain bounds encode : List Rat) (parts : List Object) :=
    function? (of 3 [("Domain", numbers domain), ("Functions", .array parts),
    ("Bounds", numbers bounds), ("Encode", numbers encode)])
  let two := of [0, 1] [1 / 2] [0, 1, 0, 1] [part 0 1, part 5 6]
  let first := of [0, 1] [0] [0, 1, 0, 1] [part 3 4, part 5 6]
  let last := of [0, 1] [1] [0, 1, 0, 1] [part 3 4, part 5 6]
  gives two [1 / 4] = some [1 / 2] && gives two [1 / 2] = some [5] && gives two [1] = some [6] && gives first [0] = some [3]
    && gives first [1 / 2] = some [11 / 2] && gives last [1] = some [5] && gives last [1 / 2] = some [7 / 2]
    && gives (of [0, 1] [] [1, 0] [part 0 1]) [1 / 4] = some [3 / 4]
    && (of [0, 1] [2] [0, 1, 0, 1] [part 0 1, part 0 1]).isNone && (of [0, 1] [] [0, 1, 0, 1] [part 0 1, part 0 1]).isNone
    && (of [0, 1] [1 / 2, 1 / 2] [0, 1, 0, 1, 0, 1] [part 0 1, part 0 1, part 0 1]).isNone
        && (of [1, 1] [1] [0, 1, 0, 1] [part 0 1, part 0 1]).isNone
    -- A function that is made of itself.
    && (function? (.reference 1 0)
        [(1, FunctionTest.of 3 [("Domain", numbers [0, 1]), ("Functions", .array [.reference 1 0]), ("Bounds", numbers []),
      ("Encode", numbers [0, 1])])]).isNone
#guard stitching_functions

/-- spec 070 FR9: a function of type 4: its inputs are on the stack, the first one below, and what is left are its outputs (7.10.5.3). -/
def programs_are_functions : Bool :=
  let of (program : String) (range : List Rat) :=
    function? (of 4 [("Domain", numbers [-1, 1, -1, 1]), ("Range", numbers range)] (some program.toUTF8))
  let double := of "{360 mul sin\n2 div\nexch 360 mul sin\n2 div\nadd\n}" [-1, 1]
  gives double [1 / 4, 1 / 4] = some [1] && gives double [1 / 12, -1 / 4] = some [-1 / 4] && gives (of "{sub}" [0, 9]) [1, -1] = some [2]
    && gives (of "{sub}" [0, 1]) [5, -7] = some [1] && gives (of "{}" [-1, 1, 0, 1]) [1, -1] = some [1, 0]
    && gives (of "{pop}" [0, 1, 0, 1]) [1, 1] = none && gives (of "{lt}" [0, 1]) [0, 1] = none && (of "{" [0, 1]).isNone
    && (function? (FunctionTest.of 4 [("Domain", numbers [0, 1])] (some "{}".toUTF8))).isNone
#guard programs_are_functions

end Pdf.FunctionTest
