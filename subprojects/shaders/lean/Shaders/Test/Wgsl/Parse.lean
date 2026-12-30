import Shaders.Wgsl.Parse
import Shaders.Wgsl.Gen.ExamplesTest

/-!
# Tests of the parser of WGSL
-/

namespace Shaders.Test.Wgsl.Parse

open Shaders.Syntax Shaders.Wgsl

/-! ## The examples of the text -/

/-- What an example is read as. Statements are put into a function, and a type behind an `alias`. Where an example does not say what it is, it
is one of the first two. -/
def readings (e : Gen.Example) : List (Except SyntaxError SyntaxTree) :=
  let asFunction := parse ("fn f() {\n" ++ e.code ++ "\n}")
  match e.scope with
  | some "module" => [parse e.code]
  | some "function" => [asFunction]
  | some "type" => [parse ("alias T = " ++ e.code ++ "\n;")]
  | _ => [parse e.code, asFunction]

/-- spec 067 FR1: every example of the text is a module by its grammar, those with an error on purpose among them, for their errors are
others. One is none: what §17.8.5 shows of a built-in function has the name of its structure, which no module can write (§3.7). -/
def examples_are_modules : Bool :=
  Gen.examples.length = 126 ∧
  (Gen.examples.filter fun e => !(readings e).any (·.isOk)).map (·.place) = ["17.8.5/1"]

#guard examples_are_modules

/-! ## Template lists -/

/-- The template lists of a text, as they are written. -/
def listsOf (text : String) : List String :=
  (templateLists .standard text.toList).reverse.map fun l => String.ofList ((text.toList.drop l.start).take (l.stop + 1 - l.start))

/-- spec 067 FR1: the phrases that the notes of §3.9 are about have the lists that they say. -/
def notes_have_their_template_lists : Bool :=
  [ ("vec3<f32>", ["<f32>"]),
    ("var<storage,read_write>", ["<storage,read_write>"]),
    ("array<vec4<f32>>", ["<f32>", "<vec4<f32>>"]),
    ("a<b || c>d", []),
    ("A ( B < C, D > ( E ) )", ["< C, D >"]),
    ("array<i32,select(2,3,a>b)>", ["<i32,select(2,3,a>b)>"]),
    ("a[b<d]>()", []),
    ("A<B<<C>", ["<B<<C>"]),
    ("A<B<=C>", ["<B<=C>"]),
    ("A<(B>=C)>", ["<(B>=C)>"]),
    ("A<(B!=C)>", ["<(B!=C)>"]),
    ("A<(B==C)>", ["<(B==C)>"])].all fun (text, lists) => listsOf text = lists

#guard notes_have_their_template_lists

/-- spec 067 FR1: an assignment, the end of a statement, a block and a colon end the search for the end of a list, and so does what closes a
bracket around it. A literal has no list, `true` among them. -/
def template_lists_have_ends : Bool :=
  ["a < b = c > d", "a < b; c > d", "a < b { c > d", "a < b : c > d", "a < b ) > d", "true < b > c", "1 < b > c"].all (listsOf · = []) ∧
  listsOf "a < b; c < d >" = ["< d >"]

#guard template_lists_have_ends

/-- spec 067 FR1, FR17: by its words the search passes over the character right behind the `=` of an assignment, so that a name of one letter has no
list there; with the profile of a browser it has one (`docs/spec-issues/wgsl-assignment-in-template-lists.md`). What stands behind a space has one
always. -/
def assignments_have_template_lists : Bool :=
  let isModule (profile : Profile) (text : String) : Bool := (parse text profile).isOk
  ["alias a=b<c>;", "fn f() { let a=b<c>(1); }", "fn f() { let x=1u<b>>1u; }", "fn f() { a+=b<c>(1); }"].all
    (fun text => isModule .chromium text ∧ ¬isModule .standard text) ∧
  ["alias a= b<c>;", "alias a=vec2<c>;", "fn f() { let x= 1u<b>>1u; }"].all fun text => isModule .chromium text ∧ isModule .standard text

#guard assignments_have_template_lists

/-! ## Tokens -/

/-- The tokens of a module, as they are written. -/
def tokensOf (source : String) : List String := match parse source with
  | .ok tree => tree.leaves.map (·.2.1)
  | .error _ => []

/-- The tokens of a module by their names in the grammar. -/
def kindsOf (source : String) : List Token := match parse source with
  | .ok tree => tree.leaves.map (·.1)
  | .error _ => []

/-- spec 067 FR1: a token is the longest one that the state allows (§3.1): `>>` ends two lists, `>>=` shifts, `07u` is none, and the name of
an attribute is an identifier elsewhere. -/
def tokens_are_the_longest : Bool :=
  tokensOf "const a = b<c<d>>;" = ["const", "a", "=", "b", "<", "c", "<", "d", ">", ">", ";"] ∧
  tokensOf "fn f() { a >>= b; }" = ["fn", "f", "(", ")", "{", "a", ">>=", "b", ";", "}"] ∧
  tokensOf "const a = 07u;" = [] ∧
  tokensOf "const a = 0x1.8p3f + 1.5e-3h + .5 + 0x.8p1 + 1. + 7u + 1e3;" =
    ["const", "a", "=", "0x1.8p3f", "+", "1.5e-3h", "+", ".5", "+", "0x.8p1", "+", "1.", "+", "7u", "+", "1e3", ";"] ∧
  kindsOf "@align(4) override align = align;" =
    [.attr, .align, .paren_left, .decimal_int_literal_2, .paren_right, .override, .ident_pattern_token, .equal, .ident_pattern_token,
      .semicolon]

#guard tokens_are_the_longest

/-- spec 067 FR1: names in other scripts, which §3.7 has, and what is no name. -/
def names_are_told_from_others : Bool :=
  ["Δέλτα", "réflexion", "Кызыл", "𐰓𐰏𐰇", "朝焼け", "سلام", "검정", "שָׁלוֹם", "गुलाबी", "փիրուզ", "_a", "a1_", "Fn"].all
    (fun name => tokensOf s!"alias {name} = f32;" = ["alias", name, "=", "f32", ";"]) ∧
  ["_", "__a", "fn", "nullptr", "1a", "a-b", "a b", "", "a€"].all fun name => tokensOf s!"alias {name} = f32;" = []

#guard names_are_told_from_others

/-- spec 067 FR1: comments (§3.3) and every code point of blankspace (§3.2) stand between tokens. A comment is no part of one, and what has no
end is no comment. -/
def comments_are_blankspace : Bool :=
  tokensOf "/* a /* b */ c */ alias// d\r\nA/**/=\u0085\u200Ef32\u2028;/* // */" = ["alias", "A", "=", "f32", ";"] ∧
  ["ali/**/as A = f32;", "alias A = f32; /* /* */", "alias A = f32; */", "alias A = f32; /*/"].all (tokensOf · = []) ∧
  (parse "// const").isOk ∧ (parse "").isOk

#guard comments_are_blankspace

/-- spec 067 FR1, FR17: by the words of §3.3 a comment ends at the `*/` of a `/*/` in it if it has no other end, and what has no end is no comment. In
the profile of a browser every `/*` begins a comment, and its end has to be there (`docs/spec-issues/wgsl-nested-comments.md`). -/
def comments_have_ends : Bool :=
  let left (profile : Profile) (text : String) : Option String := (removeComments profile text.toList).toOption.map String.ofList
  left .standard "/*/*/a" = some "     a" ∧ left .chromium "/*/*/a" = none ∧
  left .standard "/*/*/a*/*/b" = some "          b" ∧ left .chromium "/*/*/a*/*/b" = some "          b" ∧
  left .standard "/*/*/*/*/a" = some "     */*/a" ∧ left .standard "/* /* /*/ */a" = some "            a" ∧ left .chromium "/* /* /*/ */a" = none ∧
  left .standard "a/*b" = some "a/*b" ∧ left .chromium "a/*b" = none ∧
  left .standard "/*/a" = some "/*/a" ∧ left .chromium "/* // */a" = some "        a" ∧ left .chromium "// /*\na" = some "     \na"

#guard comments_have_ends

/-- The first comment of a text and what stands around it: at the first place where one begins, with its end. -/
def firstComment (before : List Char) : List Char → Option (List Char × Nat × List Char)
  | '/' :: '/' :: rest => let (n, rest) := skipLine 2 rest; some (before.reverse, n, rest)
  | '/' :: '*' :: rest => match blockComment .standard rest with
    | some (n, rest) => some (before.reverse, n, rest)
    | none => firstComment ('/' :: before) ('*' :: rest)
  | c :: rest => firstComment (c :: before) rest
  | [] => none
termination_by text => text.length

/-- The two steps of §3.1 as they stand there, at most so many times: “Replace the first comment with a space code point (U+0020). Repeat until no
comments remain.” -/
def removeByRepeating : (fuel : Nat) → List Char → List Char
  | 0, text => text
  | fuel + 1, text => match firstComment [] text with
    | some (before, n, rest) => removeByRepeating fuel (before ++ List.replicate n ' ' ++ rest)
    | none => text

/-- All texts of so many characters out of some. -/
def textsOf (letters : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => (textsOf letters n).flatMap fun text => letters.map (· :: text)

/-- spec 067 FR1, FR17: a text loses its comments as if the first one were replaced again and again. In `/* // /*` with a `*/` on the next line the first
comment is the line-ending one, and only without it the other one has an end. -/
def comments_are_removed_one_by_one : Bool :=
  (removeComments .standard "/* // /*\n*/a".toList).toOption = some "           a".toList &&
  (List.range 9).all fun n => (textsOf ['/', '*', '\n'] n).all fun text =>
    (removeComments .standard text).toOption = some (removeByRepeating 9 text)

#guard comments_are_removed_one_by_one

/-! ## Errors -/

/-- What is wrong with a text that is no module. -/
def errorOf (source : String) (profile : Profile := .standard) : Option SyntaxError := match parse source profile with
  | .ok _ => none
  | .error e => some e

/-- spec 067 FR1: every error of the parser, at its place in the text with its comments. -/
def errors_have_places : Bool :=
  errorOf "const a = \u0000;" = some (.nullCodePoint 10) ∧
  errorOf "\ufeffconst a = 1;" = some (.noToken 0) ∧
  errorOf "/* é */ const a = $;" = some (.noToken 18) ∧
  errorOf "const a = 1 enable f16;" = some (.noToken 12) ∧
  errorOf "fn f() { let y = a--b; }" = none ∧
  errorOf "fn f() { let y = a--b; }" .firefox = some (.unexpected 18 "--") ∧
  errorOf "fn f() { let y = a++b; }" = some (.noToken 19) ∧
  errorOf "fn f() { let y = a - -b; }" = none ∧
  errorOf "fn f() { return" = some .unfinished ∧
  errorOf "fn if() {}" = some (.reserved 3 "if") ∧
  errorOf "fn final() {}" = some (.reserved 3 "final") ∧
  errorOf "const __a = 1;" = some (.underscores 6 "__a") ∧
  errorOf "const a = b.__c;" = some (.underscores 12 "__c") ∧
  -- The name of a rule for diagnostics is no identifier (§3.8).
  errorOf "diagnostic(off, __a);" = none ∧
  errorOf "diagnostic(off, __a);" .chromium = some (.underscores 16 "__a") ∧
  errorOf "const a = 6 /* b" .chromium = some (.openComment 12)

#guard errors_have_places

/-- Modules, each with whether it is one by the text, for Chromium, for Firefox and for WebKit. -/
def verdicts : List (String × Bool × Bool × Bool × Bool) := [
    ("/*/*/ const a = 1;", true, false, false, false),
    ("/*/*/ const a = 1; */ */", true, true, true, true),
    ("/* /*/ a */ */ const a = 1;", true, true, true, true),
    ("/*/ const a = 1;", false, false, false, false),
    ("/* // /*\n*/ const a = 1;", true, false, false, false),
    ("fn f(p: ptr<function, i32>) -> i32 { return 6/*p; }", true, false, false, false),
    ("fn f(p: ptr<function, i32>) -> i32 { return 6/ *p; }", true, true, true, true),
    ("fn f() { let c = 2u; let x=1u<c>>1u; }", false, true, true, true),
    ("fn f() { let c = 2u; let x= 1u<c>>1u; }", true, true, true, true),
    ("diagnostic(off, foo);", true, true, true, true),
    ("diagnostic(off, __foo);", true, false, false, false),
    ("diagnostic(off, foo.__a);", true, false, false, false),
    ("diagnostic(off, final);", false, false, true, false),
    ("diagnostic(off, foo.if);", false, false, true, false),
    ("@final fn f() {}", false, false, false, false),
    ("@__foo fn f() {}", true, false, false, false),
    ("enable __foo;", true, false, false, false),
    -- §3.1: whether `--` is one token or two.
    ("const a = 1--2;", true, true, false, true),
    ("const a = --1;", true, true, false, true),
    ("fn f() { let a = 1; let b = a--2; }", true, true, false, true),
    ("fn f() { let a = 1; let b = a---2; }", true, true, false, true),
    ("fn f() { let a = 1; let b = abs(a)--a; }", true, true, false, true),
    ("fn f() { let a = 1; let b = a - -2; }", true, true, true, true),
    ("fn f() { let a = 1; let b = a++2; }", false, false, false, false),
    ("fn f() { var a = 1; a--; a --; (a)--; }", true, true, true, true),
    ("fn f() { var a = 1; a--2; }", false, false, false, false),
    ("fn f() { var a = 1; a = (a--); }", false, false, false, false),
    ("fn f() { var a = array(1); a[0--0]--; }", true, true, false, true),
    ("fn f() { for (var i = 1--1; i < 2--1; i--) {} }", true, true, false, true),
    -- §9.4.9: what stands behind the last statement of a continuing block.
    ("fn f() { loop { continuing { break if true;; } } }", false, true, false, false),
    ("fn f() { loop { continuing { break if true; ; ; } } }", false, true, false, false),
    ("fn f() { loop { continuing { break if true; {} } } }", false, false, false, false),
    ("fn f() { loop { continuing { break if true; } ; } }", false, false, false, false),
    ("fn f() { loop { continuing { break if true; } } ; }", true, true, true, true)]

/-- spec 067 FR11: each profile takes the modules that its browser took, and refuses the others. Chromium and Firefox were run (`docs/disagreements.md` has
their versions), and what WebKit does is read in its source. -/
def profiles_do_as_browsers : Bool :=
  verdicts.all fun (text, byTheText, chromium, firefox, webkit) =>
    [(Profile.standard, byTheText), (.chromium, chromium), (.firefox, firefox), (.webkit, webkit)].all fun (profile, takes) =>
      (parse text profile).isOk = takes

#guard profiles_do_as_browsers

/-- spec 067 FR1: where the grammar has no rule for two operators side by side, one of them needs parentheses. -/
def operators_need_parentheses : Bool :=
  ["a && b || c", "a | b & c", "a < b < c", "a << b << c", "a & b + c"].all (fun e => (errorOf s!"const x = {e};").isSome) ∧
  ["(a && b) || c", "a | (b & c)", "a + b * c - d", "a < b + c", "a & (b + c)", "!a && -b < ~c"].all
    fun e => (errorOf s!"const x = {e};").isNone

#guard operators_need_parentheses

/-- spec 067 FR1: the lines of a text are counted by the line breaks of §3.2, of which one has two characters. -/
def lines_are_counted : Bool :=
  [0, 1, 2, 4, 5, 6].map (lineOf "a\r\nb\u2028\nc".toList) = [(1, 1), (1, 2), (1, 3), (2, 2), (3, 1), (4, 1)]

#guard lines_are_counted

/-! ## Trees -/

/-- No text with something else in it than what can stand between tokens is read as no token. -/
theorem nothing_is_not_read (profile : Profile) (place : Nat) (text : List Char) (h : text.all (isGap profile) = false) : ¬Reads profile place text [] := by
  intro reads
  generalize tokens : ([] : List (Token × String × Nat)) = all at reads
  cases reads with
  | done _ blank => rw [h] at blank; cases blank
  | more => cases tokens

/-- spec 067 FR1, spec 005 FR13: `parse_reads` refuses a parser that gives a tree without tokens for every text, one that leaves out a token,
and one that takes another character for the start of a template list, with every profile. -/
theorem wrong_trees_are_refused (profile : Profile) :
    ¬Reads profile 0 "a b".toList [] ∧ ¬Reads profile 0 "a b".toList [(.ident_pattern_token, "a", 0)] ∧
      ¬Reads profile 0 "(".toList [(.template_args_start, "(", 0)] := by
  have gap (c : Char) (h : isBlank c = false) (h' : c ≠ ';') : isGap profile c = false := by simp [isGap, h, h']
  refine ⟨nothing_is_not_read _ _ _ (by simp [gap 'a' (by decide) (by decide)]), fun reads => ?_, fun reads => ?_⟩
  rotate_left
  · generalize "(".toList = chars at reads
    generalize tokens : [((Token.template_args_start, "(", 0) : Token × String × Nat)] = all at reads
    cases reads with
    | done => cases tokens
    | more _ _ spells =>
      obtain ⟨same, -⟩ := List.cons.inj tokens
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, -⟩ := same
      exact absurd spells (by simp [Token.Spells, Token.pattern, Pattern.Matches])
  generalize chars : "a b".toList = text at reads
  generalize tokens : [((Token.ident_pattern_token, "a", 0) : Token × String × Nat)] = all at reads
  cases reads with
  | done => cases tokens
  | @more _ blank rest t text left _ _ rest_reads =>
    obtain ⟨same, rfl⟩ := List.cons.inj tokens
    simp only [Prod.mk.injEq] at same
    obtain ⟨-, rfl, place⟩ := same
    obtain rfl : blank = [] := List.eq_nil_of_length_eq_zero (by omega)
    have : 'a' :: [' ', 'b'] = 'a' :: rest := by simpa using chars
    exact nothing_is_not_read _ _ _ (by rw [← (List.cons.inj this).2]; simp [gap 'b' (by decide) (by decide)]) rest_reads

end Shaders.Test.Wgsl.Parse
