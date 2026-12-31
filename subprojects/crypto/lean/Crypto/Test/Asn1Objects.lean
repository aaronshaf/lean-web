import Crypto.Test.Asn1

/-!
# Classes, objects, tables and parameters

More cases of our own, as in `Test/Asn1.lean`, for X.681, X.682, X.683 and X.690.
-/

namespace Crypto.Test.Asn1

open Crypto.Asn1 Crypto.Ber

/-! ## What the second reading of X.681, X.682 and X.683 found -/

/-- Whether each pair is right on one side and wrong on the other by the rule that it names, in modules with these tags, read with others. -/
def isOnBothSidesWith (tags : String) (others : List String) (all : List (String × String × String)) : Bool :=
  let faults (body : String) : Option (List String) := (specOf (others ++ [withIn body tags])).map fun spec => (spec.wrong.map (·.rule)).eraseDups
  all.all fun (rule, right, wrong) => faults right == some [] && (faults wrong).any (·.contains rule)

/-- spec 063 FR8: classes (X.681, 9 and 10): a default is what its field asks for; the links in the path of a type are objects; a name of capital letters is a type's
or a class's by what it is assigned or given; no value field has an open type in it; and what the syntax of a class may be. -/
def reading_of_classes : Bool := isOnBothSides [
  ("X.681, 9.6", "C ::= CLASS { &v INTEGER (1..3) DEFAULT 3 }", "C ::= CLASS { &v INTEGER (1..3) DEFAULT 4 }"),
  ("X.681, 9.8 b", "C ::= CLASS { &T DEFAULT INTEGER, &v &T DEFAULT 5 }", "C ::= CLASS { &T DEFAULT INTEGER, &v &T DEFAULT TRUE }"),
  ("X.681, 9.9", "C ::= CLASS { &V INTEGER DEFAULT { 1 | 2 } }", "C ::= CLASS { &V INTEGER DEFAULT { TRUE } }"),
  ("X.681, 9.10 b", "C ::= CLASS { &T DEFAULT INTEGER, &V &T DEFAULT { 1 } }", "C ::= CLASS { &T DEFAULT INTEGER, &V &T DEFAULT { TRUE } }"),
  ("X.681, 9.11", "D ::= CLASS { &id INTEGER } d D ::= { &id 1 } C ::= CLASS { &o D DEFAULT d }",
    "D ::= CLASS { &id INTEGER } E ::= CLASS { &x BOOLEAN } e E ::= { &x TRUE } C ::= CLASS { &o D DEFAULT e }"),
  ("X.681, 9.12", "D ::= CLASS { &id INTEGER } S D ::= { { &id 1 } } C ::= CLASS { &S D DEFAULT { S } }",
    "D ::= CLASS { &id INTEGER } E ::= CLASS { &x BOOLEAN } S E ::= { { &x TRUE } } C ::= CLASS { &S D DEFAULT { S } }"),
  ("X.681, 9.8", "O ::= CLASS { &Type } C ::= CLASS { &o O, &v &o.&Type }", "O ::= CLASS { &Type } C ::= CLASS { &O O, &v &O.&Type }"),
  ("X.681, 11.7", "INT ::= INTEGER C ::= CLASS { &code INT } c C ::= { &code 5 }", "INT ::= INTEGER C ::= CLASS { &code INT } c C ::= { &code TRUE }"),
  ("X.681, 11.7", "C { K } ::= CLASS { &o K } D ::= CLASS { &id INTEGER } d D ::= { &id 1 } E ::= C { D } e E ::= { &o d }",
    "C { K } ::= CLASS { &o K } E ::= C { INTEGER } e E ::= { &o TRUE }"),
  ("X.681, 14.2 a", "O ::= CLASS { &id INTEGER } C ::= CLASS { &v SEQUENCE { a O.&id } }", "O ::= CLASS { &Type } C ::= CLASS { &v SEQUENCE { a O.&Type } }"),
  ("X.681, 14.2 a", "O ::= CLASS { &id INTEGER } C ::= CLASS { &V O.&id }", "O ::= CLASS { &Type } C ::= CLASS { &V O.&Type }"),
  -- 10.6: a word of the syntax is never a setting.
  ("X.681, 11.6", "C ::= CLASS { &Type OPTIONAL, &code INTEGER } WITH SYNTAX { [&Type] RESULT &code } c C ::= { RESULT 5 }",
    "C ::= CLASS { &Type OPTIONAL, &code INTEGER } WITH SYNTAX { [&Type] RESULT &code } c C ::= { INTEGER 5 }"),
  ("X.681, 10.12 b", "D ::= CLASS { &id INTEGER } C ::= CLASS { &o D OPTIONAL, &v INTEGER } WITH SYNTAX { [OBJ &o] VALUE &v }",
    "D ::= CLASS { &id INTEGER } C ::= CLASS { &o D OPTIONAL, &v INTEGER } WITH SYNTAX { [&o] &v }"),
  ("X.681, 10.12 b", "D ::= CLASS { &id INTEGER } C ::= CLASS { &V INTEGER OPTIONAL, &O D } WITH SYNTAX { [VALUES &V] OF &O }",
    "D ::= CLASS { &id INTEGER } C ::= CLASS { &V INTEGER OPTIONAL, &O D } WITH SYNTAX { [&V] &O }"),
  ("X.681, 10.12 c", "C ::= CLASS { &a INTEGER OPTIONAL, &b INTEGER OPTIONAL, &c INTEGER } WITH SYNTAX { [A &a [B &b]] C &c }",
    "C ::= CLASS { &a INTEGER OPTIONAL, &b INTEGER OPTIONAL, &c INTEGER } WITH SYNTAX { [A &a [B &b]] B &c }")]

#guard reading_of_classes

/-- spec 063 FR8: objects and sets of them (X.681, 8.2, 9.7, 11 and 12), also where they are written inside of others, and what is taken from them (X.681, 15): through
links that are sets, from one object or from a set of them as Table 1 says, and nothing where all cells are empty. -/
def reading_of_objects : Bool := isOnBothSides [
  ("X.681, 11.5", "C ::= CLASS { &a INTEGER } c C ::= { &a 5 }", "C ::= CLASS { &a INTEGER } c C ::= { A 5 }"),
  ("X.681, 11.7", "C ::= CLASS { &id INTEGER, &v INTEGER } S C ::= { { &id 1, &v 2 } }", "C ::= CLASS { &id INTEGER, &v INTEGER } S C ::= { { &id 1, &v TRUE } }"),
  ("X.681, 9.7", "C ::= CLASS { &id INTEGER UNIQUE } D ::= CLASS { &S C } d D ::= { &S { { &id 1 } | { &id 2 } } }",
    "C ::= CLASS { &id INTEGER UNIQUE } D ::= CLASS { &S C } d D ::= { &S { { &id 1 } | { &id 1 } } }"),
  ("X.681, 12.2", "C ::= CLASS { &id INTEGER, &Next C OPTIONAL } T C ::= { { &id 2 } } S C ::= { { &id 1, &Next { T } } }",
    "C ::= CLASS { &id INTEGER, &Next C OPTIONAL } S C ::= { { &id 1, &Next { S } } }"),
  ("X.681, 12.3", "C ::= CLASS { &id INTEGER } S C ::= { ... }", "C ::= CLASS { &id INTEGER } a C ::= { &id 1 } S C ::= { a EXCEPT a, ... }"),
  ("X.681, 8.2", "D ::= CLASS { &id INTEGER } C ::= CLASS { &E D } e D ::= { &id 1 } o C ::= { &E { e } } S D ::= { o.&E }",
    "D ::= CLASS { &id INTEGER } E ::= CLASS { &x BOOLEAN } C ::= CLASS { &E E } e E ::= { &x TRUE } o C ::= { &E { e } } S D ::= { o.&E }"),
  -- 14.3: braces around an object are a table, and around no object a value.
  ("16.2", "C ::= CLASS { &v INTEGER } a C ::= { &v 1 } A ::= C.&v ({ a }) x A ::= 1", "C ::= CLASS { &v INTEGER } a C ::= { &v 1 } A ::= C.&v ({ a }) x A ::= 2"),
  ("16.2", "C ::= CLASS { &v SEQUENCE { a INTEGER } } A ::= C.&v ({ a 1 }) x A ::= { a 1 }", "C ::= CLASS { &v SEQUENCE { a INTEGER } } A ::= C.&v ({ a 1 }) x A ::= { a 2 }"),
  -- 15.2 and 15.10: through a set in the path; 15.12: all cells empty.
  ("16.2", "E ::= CLASS { &code INTEGER UNIQUE } O ::= CLASS { &Linked O OPTIONAL, &Errors E OPTIONAL } o O ::= { &Errors { { &code 1 } } } p O ::= { &Linked { o } } S O ::= { p } Y INTEGER ::= { S.&Linked.&Errors.&code } y Y ::= 1",
    "E ::= CLASS { &code INTEGER UNIQUE } O ::= CLASS { &Linked O OPTIONAL, &Errors E OPTIONAL } o O ::= { &Errors { { &code 1 } } } p O ::= { &Linked { o } } S O ::= { p } Y INTEGER ::= { S.&Linked.&Errors.&code } y Y ::= 2"),
  ("X.681, 15.12", "E ::= CLASS { &code INTEGER UNIQUE } O ::= CLASS { &Errors E OPTIONAL } o O ::= { &Errors { { &code 1 } } } S O ::= { o, ... } T ::= E.&code ({ S.&Errors })",
    "E ::= CLASS { &code INTEGER UNIQUE } O ::= CLASS { &Errors E OPTIONAL } o O ::= { } S O ::= { o, ... } T ::= E.&code ({ S.&Errors })"),
  -- 15.7: the set of one object; 15.5 and 15.11: what Table 1 does not permit.
  ("16.2", "C ::= CLASS { &V INTEGER } o C ::= { &V { 1 | 2 } } T INTEGER ::= { o.&V } t T ::= 2", "C ::= CLASS { &V INTEGER } o C ::= { &V { 1 | 2 } } T INTEGER ::= { o.&V } t T ::= 3"),
  ("X.681, 15.11", "C ::= CLASS { &Type } o C ::= { &Type INTEGER } T ::= o.&Type t T ::= 1", "C ::= CLASS { &Type } S C ::= { { &Type INTEGER } | { &Type BOOLEAN } } T ::= S.&Type"),
  ("X.681, 15.11", "C ::= CLASS { &Type, &v &Type } o C ::= { &Type INTEGER, &v 1 } x INTEGER ::= o.&v", "C ::= CLASS { &Type, &v &Type } S C ::= { { &Type INTEGER, &v 1 } } T ::= S.&v"),
  -- C.6.2 with values from objects.
  ("C.6.2", "C ::= CLASS { &v INTEGER } S C ::= { { &v 7 } | { &v 9 } } Z ::= INTEGER (0..8) (S.&v)", "C ::= CLASS { &v INTEGER } S C ::= { { &v 7 } | { &v 9 } } Z ::= INTEGER (0..5) (S.&v)")]

#guard reading_of_objects

/-- spec 063 FR8: tables (X.682, 10 and annex A): a set of the class of the field, components that are values, and the levels behind `@`; an open type beside a component
that nothing tells from it (X.681, 14.2 b, and X.680, 52.7.3). -/
def reading_of_tables : Bool := isOnBothSides [
  ("X.682, 10.4", "C ::= CLASS { &id INTEGER } S C ::= { { &id 1 } } A ::= C.&id ({S})", "C ::= CLASS { &id INTEGER } D ::= CLASS { &id INTEGER } S D ::= { { &id 1 } } A ::= C.&id ({S})"),
  ("X.682, 10.15", "C ::= CLASS { &id INTEGER UNIQUE, &Type } S C ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { id C.&id ({S}), v C.&Type ({S}{@id}) }",
    "C ::= CLASS { &id INTEGER UNIQUE, &Type } D ::= CLASS { &id INTEGER UNIQUE, &Type } S D ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { id C.&id ({S}), v C.&Type ({S}{@id}) }"),
  ("X.682, 10.15", "C ::= CLASS { &id INTEGER UNIQUE, &Type } S C ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { id C.&id ({S}), v C.&Type ({S}{@id}) }",
    "C ::= CLASS { &id INTEGER UNIQUE, &Type } S C ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { t C.&Type ({S}), v C.&Type ({S}{@t}) }"),
  -- 10.7 and 10.10: one point is the sequence around it, each point more one level up.
  ("X.682, 10.9", "C ::= CLASS { &id INTEGER UNIQUE, &Type } S C ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { id C.&id ({S}), b SEQUENCE OF SEQUENCE { v C.&Type ({S}{@...id}) } }",
    "C ::= CLASS { &id INTEGER UNIQUE, &Type } S C ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { id C.&id ({S}), b SEQUENCE OF SEQUENCE { v C.&Type ({S}{@.id}) } }"),
  ("16.2", "B ::= TYPE-IDENTIFIER S B ::= { { INTEGER IDENTIFIED BY {1 2 1} } | { BOOLEAN IDENTIFIED BY {1 2 2} } } T ::= INSTANCE OF B ({S}) x T ::= { type-id {1 2 2}, value BOOLEAN : TRUE }",
    "B ::= TYPE-IDENTIFIER S B ::= { { INTEGER IDENTIFIED BY {1 2 1} } | { BOOLEAN IDENTIFIED BY {1 2 2} } } T ::= INSTANCE OF B ({S}) x T ::= { type-id {1 2 1}, value BOOLEAN : TRUE }")] &&
  isOnBothSidesWith "EXPLICIT TAGS" [] [
    ("29.3", "O ::= CLASS { &Type } A ::= CHOICE { a [0] O.&Type, b INTEGER }", "O ::= CLASS { &Type } A ::= CHOICE { a O.&Type, b INTEGER }"),
    ("27.3", "O ::= CLASS { &Type } A ::= SET { a [0] O.&Type, b INTEGER }", "O ::= CLASS { &Type } A ::= SET { a O.&Type, b INTEGER }"),
    ("25.6.1", "O ::= CLASS { &Type } A ::= SEQUENCE { a O.&Type, b INTEGER }", "O ::= CLASS { &Type } A ::= SEQUENCE { a O.&Type OPTIONAL, b INTEGER }"),
    ("25.6.1", "A ::= SEQUENCE { a INTEGER OPTIONAL, ... }", "O ::= CLASS { &Type } A ::= SEQUENCE { a O.&Type OPTIONAL, ... }")]

#guard reading_of_tables

/-- spec 063 FR8: the tag of a value of a field in XML is the name of the type that is written for the field, in its class or in an object (X.681, 14.10, 14.12 and 15.6),
and ENCODED BY takes an object identifier by its name (X.682, 11.3). -/
def reading_of_names : Bool := isOnBothSides [
  ("26.10", "Foo ::= INTEGER C ::= CLASS { &v Foo } L ::= SEQUENCE OF C.&v a ::= <L><Foo>5</Foo></L>", "Foo ::= INTEGER C ::= CLASS { &v Foo } L ::= SEQUENCE OF C.&v a ::= <L><INTEGER>5</INTEGER></L>"),
  ("26.10", "Foo ::= INTEGER C ::= CLASS { &T } o C ::= { &T Foo } L ::= SEQUENCE OF o.&T a ::= <L><Foo>5</Foo></L>", "Foo ::= INTEGER C ::= CLASS { &T } o C ::= { &T Foo } L ::= SEQUENCE OF o.&T a ::= <L><INTEGER>5</INTEGER></L>"),
  ("14.9", "rules OBJECT IDENTIFIER ::= {2 1 2 1} A ::= OCTET STRING (CONTAINING INTEGER ENCODED BY rules)", "rules INTEGER ::= 5 A ::= OCTET STRING (CONTAINING INTEGER ENCODED BY rules)")]

#guard reading_of_names

/-- spec 063 FR8: what the second reading of X.690 found: a time goes over the end of a year in UTC, both ways, and out of the years with four digits it has no such
form (11.7.1 and 11.8.1); minutes of a difference that are zero go (11.9.1 b); and an escape sequence that nobody knows is refused (8.23.5.1; docs/open-points.md). -/
def reading_of_x690 : Bool :=
  let utc (isShort : Bool) (text : String) : Option String := (GeneralTime.read isShort text.toList).bind (·.write isShort)
  let escapes (register : Option (List Registered)) (own : Octets) := (wrongEscapes register false "TeletexString" false own.length [] own).map (·.rule)
  utc true "000101000000+0100" == some "991231230000Z" && utc true "991231230000-0100" == some "000101000000Z" &&
  utc false "20000101000000+0100" == some "19991231230000Z" && utc false "20001231230000-0100" == some "20010101000000Z" &&
  utc false "20000301000000+0100" == some "20000229230000Z" && utc false "19000301000000+0100" == some "19000228230000Z" &&
  utc false "00000101000000+0100" == none && utc false "99991231230000-0100" == none &&
  (Time.read "10:00+02:00").map (·.write) == some "10:00+02" && (Time.read "10:00+02:01").map (·.write) == some "10:00+02:01" &&
  escapes none [0x1B, 0x28, 0x7E] == some "X.690, 8.23.5.1" && escapes (some [⟨102, [(0, [0x28, 0x7E])]⟩]) [0x1B, 0x28, 0x7E] == none

#guard reading_of_x690

/-- spec 063 FR8: parameters that come back (X.683, 8.7, 8.8 and 8.11): given alone and without a comment, or without any parameter; through what is OPTIONAL, and a
default is not; and no governor that needs what is defined. Objects that are written alike in two modules are two (X.683, 9.8). -/
def reading_of_parameters : Bool := isOnBothSides [
  ("X.683, 8.7", "L { T } ::= SEQUENCE { e T, n L { T } OPTIONAL } I ::= L { INTEGER }", "L { T } ::= SEQUENCE { e T, n L { [0] T } OPTIONAL } I ::= L { INTEGER }"),
  ("X.683, 8.7", "L { T } ::= SEQUENCE { e T, n L { T } OPTIONAL } I ::= L { INTEGER }", "L { T } ::= SEQUENCE { e T, n L { T -- c -- } OPTIONAL } I ::= L { INTEGER }"),
  ("X.683, 8.8", "L { T } ::= CHOICE { e T, n L { T } } I ::= L { INTEGER }", "L { T } ::= SEQUENCE { e T, n L { T } DEFAULT { e 1 } }"),
  ("X.683, 8.8", "C { T } ::= CLASS { &v T, &o D OPTIONAL } D ::= C { INTEGER }", "C { T } ::= CLASS { &v T, &o D } D ::= C { INTEGER }"),
  ("X.683, 8.11", "B { G : g } ::= INTEGER (g) G ::= INTEGER (1..9) A ::= B { 5 }", "B { G : g } ::= INTEGER (g) G ::= INTEGER (A) A ::= B { 5 }")] &&
  isOnBothSidesWith "AUTOMATIC TAGS" ["O DEFINITIONS AUTOMATIC TAGS ::= BEGIN C ::= CLASS { &id INTEGER UNIQUE } n INTEGER ::= 1 S C ::= { { &id n } } END"] [
    ("16.2", "IMPORTS C, S FROM O; n INTEGER ::= 2 T C ::= { { &id n } | S } t C.&id ({T}) ::= 1", "IMPORTS C, S FROM O; n INTEGER ::= 2 T C ::= { { &id n } | S } t C.&id ({T}) ::= 3"),
    ("16.2", "IMPORTS C, S FROM O; n INTEGER ::= 2 T C ::= { { &id n } | S } t C.&id ({T}) ::= 2", "IMPORTS C, S FROM O; n INTEGER ::= 2 T C ::= { { &id n } | S } t C.&id ({T}) ::= 4")]

#guard reading_of_parameters

/-- spec 063 FR8: a value by its name is one of the type that takes it (X.680, C.6.1, sentence 2), and the modules that the text itself gives can be imported from by their
identifiers (X.680, 13.12, 42.1.1, B.2 and D.2). -/
def values_by_name : Bool := isOnBothSides [
  ("C.6.1", "a VisibleString ::= \"20201230101500Z\" b GeneralizedTime ::= a", "a VisibleString ::= \"noon\" b GeneralizedTime ::= a"),
  ("C.6.1", "a GeneralizedTime ::= \"20201230101500Z\" b VisibleString ::= a", "a GeneralizedTime ::= \"20201230101500Z\" b UTCTime ::= a"),
  ("C.6.1", "a VisibleString ::= \"123\" b NumericString ::= a", "a VisibleString ::= \"abc\" b NumericString ::= a"),
  ("C.6.1", "a TIME ::= \"1985-04-12\" b DATE ::= a", "a TIME ::= \"12:00\" b DATE ::= a"),
  ("13.12", "IMPORTS cr, lf FROM ASN1-CHARACTER-MODULE { 2 1 0 0 0 }; x IA5String ::= {cr, lf}",
    "IMPORTS cr, lf FROM ASN1-CHARACTER-MODULE; x IA5String ::= {cr, lf}"),
  ("16.2", "IMPORTS YEAR FROM DefinedTimeTypes { 2 1 0 0 3 }; x YEAR ::= \"1985\"",
    "IMPORTS YEAR FROM DefinedTimeTypes { 2 1 0 0 3 }; x YEAR ::= \"1985-04\""),
  ("16.2", "IMPORTS ber FROM ASN1-Object-Identifier-Module { 2 1 0 0 1 }; A ::= OBJECT IDENTIFIER (ber) x A ::= {2 1 1}",
    "IMPORTS ber FROM ASN1-Object-Identifier-Module { 2 1 0 0 1 }; A ::= OBJECT IDENTIFIER (ber) x A ::= {2 1 2}")]

#guard values_by_name

/-- spec 063 FR8: numbers that would need more memory or time than there is are answered without them: exponents of REAL (X.680, 21.3 and 51.4.2), repetitions in a
pattern (X.680, A.2.10), bits by their names (X.680, 22.15), and sizes (X.680, 49.7). -/
def large_numbers : Bool :=
  let pattern (text value : String) : Option Bool := (Regex.read (fun _ => none) text.toList).map (·.matches (value.toList.map Char.toNat))
  isOnBothSides [
    ("16.2", "A ::= REAL (0..1E99999999999) a A ::= 1E99999999998", "A ::= REAL (0..1E99999999999) a A ::= -1E99999999998"),
    ("16.2", "A ::= REAL (0..1) a A ::= 1E-99999999998", "A ::= REAL (1E-99999999999..1E-99999999998) a A ::= 1E-99999999997"),
    ("16.2", "A ::= REAL (0..1E9) a A ::= {mantissa 1, base 2, exponent 29}", "A ::= REAL (0..1E9) a A ::= {mantissa 1, base 2, exponent 30}"),
    ("21.8", "R ::= REAL (WITH COMPONENTS {..., base (2)}) r R ::= 1E-300", "R ::= REAL (WITH COMPONENTS {..., base (2)}) r R ::= 1E-99999999998"),
    ("22.13", "T ::= BIT STRING { a(0), b(1048575) } x T ::= {b}", "T ::= BIT STRING { a(0), b(2147483647) } x T ::= {b}")] &&
  pattern "(a*)#(4294967295,)" "aaa" == some true && pattern "(a*)#2147483647" "ab" == none.or (some false) && pattern "a#(4294967295,)" "aaa" == some false

#guard large_numbers

end Crypto.Test.Asn1
