import Crypto.Test.Asn1

/-!
# Values of ASN.1 on both sides of a limit

More cases of our own, as in `Test/Asn1.lean`: values that are of their type's kind and others that are not, modules up to their last item, and types in every place that has one.
-/

namespace Crypto.Test.Asn1

open Crypto.Asn1 Crypto.Ber

/-- spec 063 FR8: a value is of its type's kind before a constraint is asked about it: a set of truth values has no number (X.680, 49.7), a type of strings no other characters (X.680, C.5.4)
and a type of times no string that is none (X.680, 46.3 and 47.3), one inside of a value too (X.680, 51.2.2 and 51.6.2), however far away a number is defined (X.680, 49.7); and a type for a set of
values has none that its governor has not (X.680, C.6.4). -/
def values_of_their_kind : Bool :=
  let ask (says : Spec → Form → Val → Result Bool) (type : String) (value : Val) : Option (Option Bool) := do
    let own ← specOf [withIn "Never ::= BOOLEAN (ALL EXCEPT (TRUE | FALSE)) Digits ::= NumericString (SIZE (1..5)) Pair ::= SEQUENCE { a INTEGER, b NULL OPTIONAL }
      Colors ::= ENUMERATED { red, ..., blue } Bare ::= OBJECT IDENTIFIER Grown ::= SEQUENCE { a NULL, ..., [[ b NULL, c INTEGER DEFAULT 5 ]] }"]
    return (says own (← (own.type? "M" type).toOption) value).toOption
  let isIn := ask fun spec own value => belongs spec spec.fuel [] own value
  let isRoot := ask isInRoot
  let far := " ".intercalate ((List.range 12).map fun i => s!"A{i + 1} ::= INTEGER (A{i})")
  isIn "Never" (.integer 5) == some (some false) && isIn "Never" (.boolean true) == some (some false) &&
    isIn "Digits" (.string [0x61, 0x62, 0x63]) == some (some false) && isIn "Digits" (.string [0x31, 0x32, 0x33]) == some (some true) &&
    isIn "Pair" (.components [("b", .null)]) == some (some false) && isIn "Pair" (.components [("a", .integer 1)]) == some (some true) &&
    isIn "Pair" (.components [("a", .integer 1), ("c", .null)]) == some (some false) &&
    -- A default stands there without the others of its group; another value brings them along (X.680, 25.12 and 25.13).
    isIn "Grown" (.components [("a", .null), ("c", .integer 5)]) == some (some true) && isIn "Grown" (.components [("a", .null), ("c", .integer 6)]) == some (some false) &&
    isIn "Grown" (.components [("a", .null), ("b", .null), ("c", .integer 6)]) == some (some true) &&
    isIn "Colors" (.enumerated "blue") == some (some true) && isIn "Colors" (.enumerated "green") == some (some false) &&
    isIn "Colors" (.unknown (.integer 7)) == some (some true) && isIn "Never" (.unknown (.integer 7)) == some (some false) &&
    -- What was added to a type is a value of it, and not in its root (X.680, 3.8.39 and 50.8); a default says nothing.
    isRoot "Colors" (.enumerated "red") == some (some true) && isRoot "Colors" (.enumerated "blue") == some (some false) && isRoot "Colors" (.unknown (.integer 7)) == some (some false) &&
    isRoot "Grown" (.components [("a", .null)]) == some (some true) && isRoot "Grown" (.components [("a", .null), ("c", .integer 5)]) == some (some true) &&
    isRoot "Grown" (.components [("a", .null), ("b", .null), ("c", .integer 6)]) == some (some false) &&
    isIn "Bare" (.arcs [2, 100]) == some (some true) && isIn "Bare" (.arcs [1, 40]) == some (some false) && isIn "Bare" (.arcs [1]) == some (some false) &&
    isOnBothSides [
      ("25.15", "S ::= SEQUENCE { a NULL, ..., b NULL, c INTEGER DEFAULT 5 } x S ::= { a NULL }", "S ::= SEQUENCE { a NULL, ..., b NULL, c INTEGER DEFAULT 5 } x S ::= { a NULL, c 6 }"),
      ("16.2", "C ::= CLASS { &id INTEGER UNIQUE, &T, &V &T } O C ::= { { &id 1, &T INTEGER, &V { ALL EXCEPT 1 } } } S ::= SEQUENCE { a C.&id ({O}), b C.&V ({O}{@a}) } x S ::= { a 1, b INTEGER : 2 }",
        "C ::= CLASS { &id INTEGER UNIQUE, &T, &V &T } O C ::= { { &id 1, &T INTEGER, &V { ALL EXCEPT 1 } } } S ::= SEQUENCE { a C.&id ({O}), b C.&V ({O}{@a}) } x S ::= { a 1, b BOOLEAN : TRUE }"),
      ("16.2", "T ::= VisibleString (UTCTime) x T ::= \"9912312359Z\"", "T ::= VisibleString (UTCTime) x T ::= \"abc\""),
      ("16.2", "C ::= CLASS { &T } S ::= SEQUENCE { a C.&T (NumericString) } x S ::= { a IA5String : \"12\" }",
        "C ::= CLASS { &T } S ::= SEQUENCE { a C.&T (NumericString) } x S ::= { a IA5String : \"abc\" }"),
      ("16.2", "C ::= CLASS { &T } S ::= SEQUENCE { a C.&T (DATE) } x S ::= { a TIME : \"2020-02-03\" }",
        "C ::= CLASS { &T } S ::= SEQUENCE { a C.&T (DATE) } x S ::= { a TIME : \"12:30:00\" }"),
      ("50.10", "S ::= SEQUENCE { a INTEGER (1..5) } T ::= S ({ a 3 })", "S ::= SEQUENCE { a INTEGER (1..5) } T ::= S ({ a 9 })"),
      ("X.683, 8.12", "S ::= SEQUENCE { a INTEGER (1..5) } A { S : v } ::= SEQUENCE { b S DEFAULT v } B ::= A { { a 3 } }",
        "S ::= SEQUENCE { a INTEGER (1..5) } A { S : v } ::= SEQUENCE { b S DEFAULT v } B ::= A { { a 9 } }"),
      ("C.6.4", "A { INTEGER (1..5) : Set } ::= INTEGER (Set) W ::= INTEGER (2..3) C ::= A { W }", "A { INTEGER (1..5) : Set } ::= INTEGER (Set) W ::= INTEGER (1..9) C ::= A { W }"),
      ("C.6.4", "A { INTEGER (1..5) : Set } ::= INTEGER (Set) W ::= INTEGER (2..3, ..., 5) C ::= A { W }",
        "A { INTEGER (1..5) : Set } ::= INTEGER (Set) W ::= INTEGER (2..3, ..., 9) C ::= A { W }"),
      ("49.7", s!"A0 ::= INTEGER (5) {far} T ::= INTEGER (A12)", s!"A0 ::= INTEGER (5) {far} T ::= INTEGER (A12 EXCEPT 5)")]

#guard values_of_their_kind

/-- spec 063 FR8: a module is looked at to its end, however long a set is, however deep a type stands and however far a name leads; and a type wherever it is written: in a
constraint, as what a parameter is given, as a setting of a class or of an object, and before a value (X.680, 49.7 and 50.10; X.681, 9.8, 10.6, 11.2 and 11.6; X.683, 8.12). -/
def modules_to_their_end : Bool :=
  let row (n : Nat) (of : Nat → String) (by_ : String := " ") : String := by_.intercalate ((List.range n).map of)
  let numbers := row 40 (fun i => toString (i + 10)) " | "
  let sizes := row 80 (fun i => s!"SIZE ({i + 5})") " | "
  let deep (first : String) := (List.range 70).foldl (fun own _ => s!"SEQUENCE OF {own}") s!"SEQUENCE \{ a NULL, ..., [[{first}: b NULL ]] }"
  let given (n : String) := row 12 (fun i => s!"P{i} \{ INTEGER : n } ::= SEQUENCE \{ a P{i + 1} \{ n } }") ++ " P12 { INTEGER : n } ::= SEQUENCE { a INTEGER (1..5) (n) } T ::= P0 { " ++ n ++ " }"
  let chain (last : String) := "C ::= CLASS { &next C OPTIONAL, &id INTEGER } " ++ row 40 (fun i => s!"o{i} C ::= \{ &next o{i + 1}, &id 1 }") ++ s!" o40 C ::= \{ {last} &id 1 }"
  let words := row 70 (fun i => s!"&f{i} INTEGER OPTIONAL") ", "
  let word (i : Nat) := String.ofList ['W', Char.ofNat (65 + i / 26), Char.ofNat (65 + i % 26)]
  let groups := row 70 (fun i => s!"[{word i} &f{i}]")
  let links (last : String) := row 20 (fun i => s!"C{i} ::= CLASS \{ &next C{i + 1} }") ++ " C20 ::= CLASS { &T, &n INTEGER } D ::= CLASS { &first C0, &v &first." ++ row 20 (fun _ => "&next") "." ++ last ++ " }"
  let q := "Q { INTEGER (1..5) : n } ::= INTEGER (0..n) P { T } ::= SEQUENCE { a T } "
  let canGetMore (body : String) : Option Bool := (specOf [withIn body]).bind fun own => ((own.type? "M" "T").toOption).map (·.isExtensible)
  canGetMore s!"T ::= OCTET STRING (SIZE (1..2, ...) | {sizes})" == some true && canGetMore s!"T ::= OCTET STRING (SIZE (1..2) | {sizes})" == some false &&
  isOnBothSides [
    ("50.10", s!"T ::= INTEGER (5..200) (5 | {numbers})", s!"T ::= INTEGER (5..200) (1 | {numbers})"),
    ("25.16", s!"T ::= {deep "2"}", s!"T ::= {deep "1"}"),
    ("50.10", given "3", given "9"),
    ("X.681, 11.2", chain "", chain "&next o0,"),
    ("X.681, 10.6", s!"C ::= CLASS \{ {words} } WITH SYNTAX \{ {groups} }", s!"C ::= CLASS \{ {words} } WITH SYNTAX \{ {groups} [TRUE] }"),
    ("X.681, 11.6", s!"C ::= CLASS \{ {words} } WITH SYNTAX \{ {groups} } o C ::= \{ {word 69} 5 }", s!"C ::= CLASS \{ {words} } WITH SYNTAX \{ {groups} } o C ::= \{ WW 5 }"),
    ("X.681, 9.8", links ".&T", links ".&n.&T"),
    ("50.10", "T ::= OCTET STRING (CONTAINING INTEGER (1..5) (3))", "T ::= OCTET STRING (CONTAINING INTEGER (1..5) (9))"),
    ("49.7", "P { T } ::= SEQUENCE { a T } A ::= P { INTEGER (1 | 2) }", "P { T } ::= SEQUENCE { a T } A ::= P { INTEGER (1 EXCEPT 1) }"),
    ("X.683, 8.12", q ++ "A ::= P { Q { 3 } }", q ++ "A ::= P { Q { 9 } }"),
    ("X.683, 8.12", q ++ "a Q { 3 } ::= 3", q ++ "a Q { 9 } ::= 3"),
    ("49.7", "C ::= CLASS { &t INTEGER (1 | 2) }", "C ::= CLASS { &t INTEGER (1 EXCEPT 1) }"),
    ("49.7", "C ::= CLASS { &T } o C ::= { &T INTEGER (1 | 2) }", "C ::= CLASS { &T } o C ::= { &T INTEGER (1 EXCEPT 1) }"),
    ("X.683, 8.6", "C ::= CLASS { &next C OPTIONAL } o { C : x } C ::= { &next x } p C ::= { } q C ::= o { p }",
      "C ::= CLASS { &next C OPTIONAL } o { C : x } C ::= { &next o { { &next x } } } p C ::= { } q C ::= o { p }")]

#guard modules_to_their_end

/-- spec 063 FR8: a type in a set has a value of the parent's root, and a set has a value, whichever side a number, a size or a name is written on, and also where the sides are
tables (X.680, 49.7 and C.6.2). What a type has got itself is in no set of its values (50.8), and stays under a constraint on its components (52.6). -/
def values_of_both_sides : Bool :=
  let c := "C ::= CLASS { &id INTEGER } "
  let table (n : Nat) (more : String := "") := s!"{c}Set C ::= \{ \{&id {n}}{more} } "
  let e := "E ::= ENUMERATED { a, b, ..., c } "
  let bits (by_ : String) := s!"T ::= BIT STRING \{ x(0) } {by_} t T ::= \{x}"
  let s := "S ::= SEQUENCE { a NULL, b BOOLEAN OPTIONAL, ..., c NULL } "
  isOnBothSides [
    ("C.6.2", "P ::= INTEGER (10) Q ::= INTEGER (ALL EXCEPT 0) X ::= P (INCLUDES Q)", "P ::= INTEGER (0) Q ::= INTEGER (ALL EXCEPT 0) X ::= P (INCLUDES Q)"),
    ("C.6.2", "P ::= INTEGER { ten(10) } (ten) Q ::= INTEGER (ALL EXCEPT 0) X ::= P (INCLUDES Q)", "P ::= INTEGER { ten(10) } (ten) Q ::= INTEGER { ten(20) } (ten) X ::= P (INCLUDES Q)"),
    ("C.6.2", "P ::= INTEGER (100..200) X ::= P (INCLUDES INTEGER (1..1000))", "P ::= INTEGER (100..200) X ::= P (INCLUDES INTEGER (1..99))"),
    ("C.6.2", table 50 ++ "X ::= C.&id ({Set}) (INCLUDES INTEGER (1..100))", table 500 ++ "X ::= C.&id ({Set}) (INCLUDES INTEGER (1..100))"),
    ("C.6.2", table 5 ++ "X ::= INTEGER (1..10) (INCLUDES C.&id ({Set}))", table 50 ++ "X ::= INTEGER (1..10) (INCLUDES C.&id ({Set}))"),
    ("C.6.2", table 50 ", ..." ++ "X ::= INTEGER (1..10) (INCLUDES C.&id ({Set}))", table 50 ++ "X ::= INTEGER (1..10) (INCLUDES C.&id ({Set}))"),
    ("C.6.2", "P ::= OCTET STRING (SIZE (10)) X ::= P (INCLUDES OCTET STRING (SIZE (1..100)))", "P ::= OCTET STRING (SIZE (10, ...)) X ::= P (INCLUDES OCTET STRING (SIZE (11..100)))"),
    -- A size comes from objects, too, as what they have in a field or as a type with a table.
    ("49.7", table 5 ++ "T ::= OCTET STRING (SIZE (Set.&id)) (SIZE (1..6))", table 5 ++ "T ::= OCTET STRING (SIZE (Set.&id)) (SIZE (6))"),
    ("49.7", table 5 ++ "N ::= C.&id ({Set}) T ::= IA5String (SIZE (N))", table 5 ++ "N ::= C.&id ({Set}) T ::= IA5String (SIZE (1..4)) (SIZE (N))"),
    ("49.7", table 50 ", ..." ++ "N ::= C.&id ({Set}) T ::= IA5String (SIZE (1..10)) (SIZE (N))", table 50 ++ "N ::= C.&id ({Set}) T ::= IA5String (SIZE (1..10)) (SIZE (N))"),
    ("49.7", "C ::= CLASS { &S INTEGER } o C ::= { &S {5} } T ::= OCTET STRING (SIZE (o.&S))", "C ::= CLASS { &S INTEGER } o C ::= { &S {5} } T ::= OCTET STRING (SIZE (o.&S)) (SIZE (4))"),
    ("16.2", table 9 ++ "N ::= C.&id ({Set}) " ++ bits "(SIZE (N))", table 0 ++ "N ::= C.&id ({Set}) " ++ bits "(SIZE (N))"),
    -- What an object has in a field is a value where the field has one (X.681, 15.5).
    ("16.2", c ++ "o C ::= { &id 5 } T ::= INTEGER (1 | o.&id) x T ::= 5", c ++ "o C ::= { &id 5 } T ::= INTEGER (1 | o.&id) x T ::= 6"),
    ("50.10", c ++ "o C ::= { &id 5 } T ::= INTEGER (1..5) (o.&id)", c ++ "o C ::= { &id 5 } T ::= INTEGER (1..4) (o.&id)"),
    ("49.7", "P ::= OCTET STRING (SIZE (4..5)) X ::= P (INCLUDES P)", "P ::= OCTET STRING (SIZE (4..5)) X ::= P (ALL EXCEPT INCLUDES P)"),
    ("49.7", bits "(SIZE (5)) (SIZE (5..6))", bits "(SIZE (5)) (SIZE (6))"),
    ("49.7", bits "(SIZE (5) | SIZE (6))", bits "(SIZE (5) ^ SIZE (6))"),
    ("16.2", bits "(SIZE (1..10) EXCEPT SIZE (5))", "T ::= BIT STRING { x(0) } (SIZE (0)) t T ::= {x}"),
    ("50.8", e ++ "T ::= E (b)", e ++ "T ::= E (c)"),
    ("50.8", e ++ "S E ::= { a | b }", e ++ "S E ::= { a | c }"),
    ("50.8", "C ::= CHOICE { a NULL, ..., b NULL } T ::= C (a : NULL)", "C ::= CHOICE { a NULL, ..., b NULL } T ::= C (b : NULL)"),
    ("50.8", "S ::= SEQUENCE { a NULL, ..., b NULL } T ::= S ({ a NULL })", "S ::= SEQUENCE { a NULL, ..., b NULL } T ::= S ({ a NULL, b NULL })"),
    ("49.7", e ++ "T ::= E (ALL EXCEPT a)", e ++ "T ::= E (ALL EXCEPT (a | b))"),
    ("16.2", e ++ "x E ::= c T ::= E (ALL EXCEPT a) y T ::= b", e ++ "T ::= E (ALL EXCEPT a) x T ::= c"),
    ("16.2", s ++ "T ::= S (WITH COMPONENTS { ..., b ABSENT }) x T ::= { a NULL, c NULL }", s ++ "T ::= S (WITH COMPONENTS { ..., b ABSENT }) x T ::= { a NULL, b TRUE, c NULL }")]

#guard values_of_both_sides

/-- spec 063 FR8: a type is looked at wherever it is written, also in what is read only when its governor is known: for a tag of the universal class (X.680, 31.2.5) and a value that its
parent has not (50.10). An exception identifier is a value of its type (53.2). -/
def types_wherever_they_stand : Bool :=
  let c := "C ::= CLASS { &id INTEGER UNIQUE, &T OPTIONAL } WITH SYNTAX { [UNIVERSAL &id] [TYPE &T] } "
  let bare := "C ::= CLASS { &id INTEGER UNIQUE, &T OPTIONAL } "
  -- Each has a type at one place; the same must be right there with a type that is right.
  let places : List (String → String) := [
    fun w => s!"T ::= SEQUENCE \{ COMPONENTS OF SEQUENCE \{ a {w} } }", fun w => s!"T ::= SEQUENCE \{ a NULL, ... ! {w} : 5 }", fun w => s!"T ::= CHOICE \{ a NULL, ... ! {w} : 5 }",
    fun w => s!"T ::= ENUMERATED \{ a, ... ! {w} : 5 }", fun w => s!"T ::= INTEGER (CONSTRAINED BY \{ {w} : 5 })", fun w => s!"T ::= INTEGER (CONSTRAINED BY \{ {w} })",
    fun w => s!"{bare}S ::= SEQUENCE \{ a C.&id (\{ \{ &id 1, &T {w} } }) }", fun w => s!"{bare}o \{ T } C ::= \{ &id 1, &T T } p C ::= o \{ {w} }",
    fun w => s!"{bare}P \{ C : O } ::= SEQUENCE \{ a C.&id (\{O}) } A ::= P \{ \{ \{ &id 1, &T {w} } } }", fun w => s!"P \{ {w} : n } ::= INTEGER (n)",
    fun w => s!"P \{ T } ::= SEQUENCE \{ a T, b {w} }", fun w => s!"P \{ T } ::= SEQUENCE \{ a T } B ::= P \{ SEQUENCE \{ a {w} } }"]
  places.all (fun at_ => broken (withIn (at_ "[5] INTEGER (1..9) (4 | 5)")) == some [] && (broken (withIn (at_ "[UNIVERSAL 5] INTEGER (1..9) (4 | 5)"))).any (·.contains "31.2.5") &&
    (broken (withIn (at_ "INTEGER (1..9) (5 | 10)"))).any (·.contains "50.10")) &&
  -- The same word can be one of a class's syntax.
  broken (withIn (c ++ "o C ::= { UNIVERSAL 5 TYPE INTEGER }")) == some [] &&
  isOnBothSides [
    ("31.2.5", "T ::= [TAG: APPLICATION 5] INTEGER", "T ::= [TAG: UNIVERSAL 5] INTEGER"), ("31.2.5", "n INTEGER ::= 5 T ::= [n] INTEGER", "n INTEGER ::= 5 T ::= [UNIVERSAL n] INTEGER"),
    ("53.2", "T ::= SEQUENCE { a NULL, ... ! INTEGER (1..5) : 5 }", "T ::= SEQUENCE { a NULL, ... ! INTEGER (1..5) : 6 }")]

#guard types_wherever_they_stand

end Crypto.Test.Asn1
