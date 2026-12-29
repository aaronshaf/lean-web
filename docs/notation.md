# The notation

The notation is the language in which this project writes down what a standard says, so that a program can read it and an auditor can compare it with the standard (spec 010). A transcription is checked against the standard's text byte for byte, and Lean definitions are generated from it.

This is what a clause of ECMA-262 looks like in it (§14.6.2, the `if` statement):

```text
clause sec-if-statement-runtime-semantics-evaluation

  rules Evaluation

  rule IfStatement : `if` `(` Expression `)` Statement `else` Statement
    let exprRef = ? Evaluation of |Expression|
    let exprValue = ToBoolean(? GetValue(exprRef))
    if exprValue is true then
      let stmtCompletion = Completion(Evaluation of |Statement|^1)
    else
      let stmtCompletion = Completion(Evaluation of |Statement|^2)
    return ? UpdateEmpty(stmtCompletion, undefined)
```

## The files of an edition

Everything about an edition is in `spec-data/ecma262/<edition>/`:

| File | What it holds |
|---|---|
| `<top clause>/<clause>.notation` | The transcription of a second-level clause with everything under it, or of a first-level clause without its subclauses. |
| `layout/<top clause>/<clause>.html` | The clause's text with a hole in the place of everything that is transcribed: headings, notes and prose stay. |
| `layout/<top clause>/<clause>.words` | Where the standard does not use a construct's usual words, which of the others it uses. |
| `contents.txt` | The parts of the standard in its order, each with its number: properties are defined in this order. |
| `phrasebook.txt` | The words of every construct. |
| `missing.txt` | The clauses with something that is not transcribed yet, and how much. `gen --check` compares it with the transcription. |
| `readings.txt` | Who has read which mark of a sentence (see "Sentences outside the lists"). `notation read` writes it. |
| `corrections.txt` | What the generated Lean has differently, because the standard contradicts itself there, or because engines or test262 do something else. |
| `LICENSE.md` | The standard's copyright notice and license. |

`cargo xtask gen` writes `lean/Ecma/Gen/<Edition>/` from the `.notation` files. `cargo xtask gen --check` prints them into the layouts and compares the result with the published `spec.html`, with the files that it imports in their place. `cargo xtask gen --coverage` lists the clauses that are not transcribed, or not whole.

`cargo run --release -p notation -- draft 14.6` reads a clause of the standard with the phrasebook and prints its notation; with `--write` it writes the three files, with `--problems` it lists the lines it can not read. A draft is only a start: what counts is what is committed and passes `--check`.

## Later texts

What comes after an edition, a proposal or a chapter that the standard's draft has by now, is a text of its own beside it, `spec-data/ecma262/<name>/`, and `about.txt` says what it is (spec 010 FR10):

```text
title: Temporal
input: tc39-temporal
file: spec.html
edition: es2026
without: sec-temporal-intl amends ECMA-402
instead: UTCOffset of sec-time-zone-offset-strings #667a3db4d1306faf
differs: sec-timestring #cbce06c0e539b631
```

- **`input` and `file`** say where its text is, and `edition` what it adds to. `without` names a chapter that is about another standard.
- **It uses the edition's words**, and `phrasebook.txt` has those that are its own. Its `corrections.txt` is like that of an edition.
- **Between `<ins>` and `</ins>`** it has what it adds to the edition's text, and between `<del>` and `</del>` what it takes out: it is read with these changes made.
- **A clause can change one of the edition**: its id is that clause's, now or in `oldids`, or its heading is a link there. The notation says so, `clause sec-temporal-date in the place of sec-date`. One with `[...]` in it, or with rows of a table and no headings, adds to the clause: `clause sec-more-sizes adds to sec-sizes`. A production that takes the place of another in words only has a line `instead`, with a number that is made of the one that is there.
- **What is changed is there.** `gen` fails when the clause or the production is not in the edition or is another one there, when a heading leads to nothing, when two texts change the same, when a text defines something again without saying what it takes the place of, when a table gets a second row for the same key, when a step still calls or a production still has what is gone, and when a correction of the edition is about what goes, unless the text corrects it too. `gen --check` also compares the heading, the steps and the grammar that such a clause had before its changes with those of the edition, since the text can have been written for an older one: `differs` has the clauses in which somebody has looked at what is not the same, with a number that is made of both.

**Where the terms of a text do not let us write down what it says**, it has no `contents.txt`, no notation and no layouts. `gen` reads it from the pinned source each time, and every line has to be read; `gen --check` prints it back all the same. What a layout would have is in a file: `marks.txt` has a line `<unit> <mark>` for each sentence that has one (see "Sentences outside the lists").

The program with Annex B has the later texts of its edition in it, since every profile but `strict-spec` has that one.

## A transcription file

A file is a list of clauses. What a clause defines is indented by two spaces, steps by four, and the steps under a step by two more. An empty line means nothing.

| Item | What it defines |
|---|---|
| `grammar` | Productions, on the lines under it (see [Grammar](#grammar)). |
| `operation ToBoolean(argument: language value): Boolean` | An abstract operation. |
| `numeric operation Number::add(x: Number, y: Number): Number` | An operation of a numeric type. |
| `host operation HostMakeJobCallback(callback: function object): JobCallback Record` | A host-defined operation. Steps under it are its default implementation; without any, the host does it. |
| `implementation operation …` | An implementation-defined operation. Steps under it are the default implementation of the standard, which this implementation has; without any, the host does it. |
| `sdo BoundNames(): List of String` | A syntax-directed operation. Its rules follow; steps under the header are for the alternatives without a rule. |
| `method HasBinding(N: String): Boolean for Declarative Environment Record as envRec` | A method of the Records of a schema, and the alias its steps use for the receiver. |
| `internal method [[Get]](…): … for ordinary object as O` | An internal method of a kind of object. |
| `function Promise.prototype.then(onFulfilled: anything, onRejected: anything)` | A built-in function. `function get Map.prototype.size` is a getter. |
| `shorthand IfAbruptCloseIterator(value: anything, iteratorRecord: anything)` | A name for some steps, written out wherever it is used. |
| `rules Evaluation` | The rules after it define more of an operation that another clause declares. In Annex B it can have facts, for rules of the main text that are also those of other alternatives: `where ruleLike(⟨Term :: ExtendedAtom⟩, ⟨Term :: Atom⟩, symbol \|ExtendedAtom\|, symbol \|Atom\|)`. |
| ``rule Statement : LabelledStatement`` | The definition of the operation for an alternative. Several `rule` lines after each other share the steps under the last one. |
| ``errors Block : `{` StatementList `}` `` | The early errors of an alternative, one per line under it. |
| `table table-…` | A table that algorithms look something up in: `` `b` => 0x0008 `` per line. With more than two columns it has their headings, `table table-x ("Element Type", "Element Size", …)`, and a step names the ones it means: `#tableValue(~table-x~, "Element Type", type, "Element Size")`, `#isInTable(~table-x~, "Code Point", cp)`. It can also name them by the numbers that they have in the text: `#tableValue(~table-x~, 1, type, 3)`. `#tableColumn(~table-x~, 1)` is the List of everything in a column. |
| `object %Promise.prototype%` | An intrinsic object, and what the clause says about it (see [Objects](#objects-of-a-realm)). |
| `property Promise.prototype.constructor` | A property that has a clause of its own and is not a function defined there. |
| `defaults` | What holds for built-in objects unless a clause says otherwise (§18). |
| `extension` | Productions of Annex B, which add to those of the main text or take their place, with what the text says about them as facts: `where augments(symbol \|IfStatement\|, ~sec-if-statement~)`, `where nonstrict()`. |
| `redefinition ParsePattern(patternText, u, v)` | Other steps for an operation of the main text, in Annex B. |
| `equation EpochTimeToDayNumber(t)` | A function of numbers that an equation of the text defines, with one step for its value, or one for each case: `if y modulo 4 != 0 then return 365`. What it calls twice with the same arguments is generated once, before the steps. |
| `constants` | Constants with their values, one `where constant(@msPerDay, 86400000𝔽, @msPerHour * …)` for each: its value, and how the text calculates it when it says so, which has to give the same number (§21.4.1.2). |

A parameter is `x: T`, `optional x: T` or `rest x: T`. A header can end in `skipping return checks` (§5.2.4.1).

**Corrections.** A transcription says what the standard says, also where that can not be run. `corrections.txt` lists the steps that are generated differently: the clause, the algorithm, the step as it is written, and the one that takes its place. Several steps can take the place of one, and all have its number then, so that a run that stops there names a step of the standard. With `adds`, a correction adds items to a clause instead, such as an early error rule that is missing. With `production`, it has another production in the place of one, and with `production A, alternative 2 #<number>` only another alternative, whose number is made of the one that is there. A step can have such a number, too, `step 7 #<number>`, and only the one that takes its place is written: so it is for a text whose words are not here. What only some engines do asks for the profile: `if #has(~limit-of-an-iterator~) and … then` holds where the profile has the correction of that name (`Profile.corrections`), and `gen` writes the names that are asked for to `Corrections.lean`. The same question on a property that a correction adds, `where #has(~internal-error~)`, gives the property to these profiles only, and `leaves out` in the place of `adds` takes a property that the standard has away from them (`PropertyDef.only`). A correction can only ask for itself, and a transcription for none. The name of a correction is that of the page in [spec-issues](spec-issues/README.md) that explains it (spec 010 FR7).

**`untranscribed`** in the place of steps, or of an early error, says that the standard defines something here that is not in the notation yet. Its text stays in the layout, `--coverage` counts it, and the generated Lean carries the mark, so that a run which needs it stops as unsupported instead of doing something wrong (spec 004 FR17).

## What Records and objects have

A table that lists what a Record, an object, a property, an execution context or an interface has is an item with that word and what it lists the members of:

| Item | A line under it |
|---|---|
| `fields Iterator Record` | `[[Done]]: Boolean`, the name of a field and its type. `for ~field~, ~method~` says for which values of [[Kind]] it is there. When steps look something up in the other columns of the table, these stand behind it: `fields Hat Record in table-hats ("Field Name", "Size", "Colour")` with `[[Top]]: integer => 2 => ~red~`. A step can then make a Record with one value in every field: `#recordOfAll(~Hat Record~, 0)`. |
| `slots bound function exotic object` | `[[BoundThis]]: language value`, an internal slot and its type. |
| `attributes property` | `[[Writable]] for data: Boolean default false`: what the attribute is there for, its type and its default value. |
| `components execution context` | `~Function~`, a state component. |
| `properties iterator interface`, `optional properties iterator interface` | `"next": function object` |
| `results numeric type` | `algorithm "Number::add": Number`, an operation and what it returns. |
| `abstract Environment Record` | `HasBinding(N: String): normal(Boolean) \| throw`: the header of a method that the schema's subclasses have steps for. |
| `closure Matcher(MatchState, MatcherContinuation): MatchState \| ~failure~` | Nothing: a kind of Abstract Closure, by what a sentence says that it takes and returns. |
| `abstract object` | `[[Set]](propertyKey, value, Receiver): Boolean`: an essential internal method. A parameter without a name is `_`. |

`cargo xtask gen` checks them against the steps, the headers of methods and the realm (spec 010 FR13): a step can not make a Record with a field that its schema does not have, nor read, ask for or set a field or slot that no table, list of slots, fact, Record or sentence of the phrasebook gives to anything. In a layout the captions of these tables are `{{members * Fields}}`, `{{abstract}}` or `{{internal}}`, and their cells `{{name}}`, `{{type}}`, `{{only}}`, `{{default}}`, `{{method}}` and `{{signature}}`; `{{name same}}` says that the type of the row above holds for this one, too. A sentence that says what a Record has is `{{record}}`, and one that says what a kind of closure takes and returns `{{closure}}`.

## Objects of a realm

What a clause says about an object, a property or a built-in function is written as facts, one `where …` line for each sentence:

```text
clause sec-properties-of-the-promise-prototype-object

  object %Promise.prototype%
    where is(%Promise.prototype%)
    where ordinary()
    where slot([[Prototype]], %Object.prototype%)

clause sec-promise.prototype.constructor

  property Promise.prototype.constructor
    where value(`Promise.prototype.constructor`, %Promise%)
```

The facts are the patterns of the phrasebook's `[fact]` section: `constructor(%C%)`, `slot([[F]], v)`, `property("name", v)`, `exotic(~Array exotic object~)`, `length(2𝔽)`, `name("[Symbol.iterator]")`, `async()`, `attributes(Record { [[Writable]]: false, … })`, `value(p, v)`, `accessor(p, …)`, `see(~sec-math-object~)` and a few more. `_NativeError_` in a name stands for each of the native errors (§20.5.6), and `_TypedArray_` for each of the constructors in the table of §23.2. A property's steps, when it has any, are those of “an object created by the following steps”.

From these items the generator makes the intrinsic objects with their properties, and the properties of the global object. The *"length"* of a function is the number of required parameters in its heading, and its *"name"* the key of its property, unless a fact says otherwise. A function that something names, such as `%Array.prototype.values%` or `%get RegExp.prototype.flags%`, is an intrinsic of its own.

## Grammar

Productions are written the way ECMA-262's source writes them, with an alternative on each line:

```text
  grammar
    ArrowFunction[In, Yield, Await] :
      ArrowParameters[?Yield, ?Await] [no LineTerminator here] `=>` ConciseBody[?In]
```

`` `if` `` is a terminal, `Name[+A, ~B, ?C]` a nonterminal with its arguments, `X?` an optional symbol, `<LF>` a code point with a name, `[+P]` and `[~P]` conditions on a parameter, `[lookahead != …]`, `[lookahead == …]`, `[lookahead ∈ …]` and `[lookahead ∉ …]` lookahead restrictions, `but not` an exclusion, `one of` a list of terminals, `> any Unicode code point` a phrase, `[> but only if …]` a condition on the text that was matched. `:`, `::` and `:::` are the syntactic, the lexical and the numeric string grammar (§5.1.5).

An alternative of a production has an id, `IfStatement.2`: the nonterminal and the position of the alternative, from 1, as written. A rule names it by its text. When a rule writes an optional symbol without its `?`, it is for Parse Nodes that have it; when it leaves it out, for those that do not.

## Steps

| Notation | The standard's usual words |
|---|---|
| `let x = e` | Let _x_ be e. |
| `let (a, b) = e` | several aliases from one List |
| `set x = e`, `set o.[[F]] = e` | Set _x_ to e. |
| `return e`, `perform e` | Return e. Perform e. |
| `throw TypeError` | Throw a *TypeError* exception. |
| `assert c` | Assert: c. |
| `assert "…"` | An assertion that a run can not check. The phrasebook lists them. |
| `note "…"` | NOTE: … |
| `if c then s`, `if c then s else t` | If c, s. If c, s; else t. |
| `if c then`, `else if c then`, `else`, with steps under them | If c, then … |
| `while c`, `until c`, `repeat` | Repeat, while c, … |
| `for each x in xs` | For each element _x_ of xs, do … |
| `for each x in xs do step` | the same on one line, with a single step |
| `by type of x in ~table-t~`, with a `case Boolean` for each type under it | Return the value that _x_ corresponds to in Table t, whose rows have the steps for each type |
| `in any order` | Perform the following substeps in an implementation-defined order … |
| `break`, `continue` | not in ECMA-262; other standards use them |
| `#append(x, xs)` | an action of the notation (see [Primitives](#primitives)) |
| `IfAbruptCloseIterator(value, iteratorRecord)` | a shorthand |
| `s; t` | two steps on one line |

`[step-label] s` is a step with an id. A closure's steps are under the step that makes it:

```text
    let stepsFulfilled = closure(value) captures (promiseCapability)
      return ? Call(promiseCapability.[[Resolve]], undefined, « value »)
```

## Expressions

| Notation | Meaning |
|---|---|
| `x`, `this`, `NewTarget` | an alias, the *this* value, NewTarget |
| `undefined`, `null`, `true`, `"text"`, `1𝔽`, `-0𝔽`, `NaN𝔽`, `1ℤ`, `%Promise%` | values of the language |
| `10`, `0x10FFFF`, `0.5`, `+∞` | mathematical values |
| `@msPerDay` | a constant that a clause of the standard defines; the generated Lean has its value |
| `~normal~`, `[[Value]]`, `` `if` ``, `<0x0020 SPACE>` | an enumeration value, a field's name, source text, a code unit |
| `« a, b »` | a List |
| `Property Descriptor { [[Value]]: v }`, `Record { [[Key]]: k }` | a Record |
| `x.[[F]]` | a field of a Record, or an internal slot of an object |
| `xs[i]` | an element of a List, from 0 |
| `ToString(x)` | an abstract operation |
| `envRec.HasBinding(N)`, `O.[[Get]](P, Receiver)` | a method of a Record, an internal method of an object |
| `f.(a, b)` | calling a closure or an algorithm that `f` holds |
| `BoundNames of \|BindingList\|`, `Contains of n with (symbol \|SuperCall\|)` | a syntax-directed operation, with arguments |
| `\|Expression\|`, `\|Statement\|^2` | the part of the Parse Node that the rule is for: its only |Expression|, its second |Statement| |
| `thisNode`, `this \|ObjectLiteral\|` | that Parse Node itself |
| `symbol \|Script\|`, `symbol \|FormalParameters[+Yield, ~Await]\|`, `` symbol `super` ``, `algorithm "Number::add"` | a grammar symbol, one with its parameters, an algorithm, as values |
| `? e`, `! e` | ReturnIfAbrupt, and an operation that never gives an abrupt completion (§5.2.4) |
| `a + b`, `a - b`, `a * b`, `a / b`, `a modulo b`, `a ^ b`, `- a` | arithmetic (§5.2.6) |
| `closure(x, optional y) captures (a)`, `job closure()` | an Abstract Closure, a Job Abstract Closure |
| `the r in rs satisfying (c)`, `all r in rs satisfying (c)` | the element that fits, a List of those that do |
| ``table (`+` => algorithm "Number::add", …)[opText]`` | the value beside `opText` in a table written in the step |
| `#stringLength(s)` | a primitive |

## Conditions

`x is y`, `x is not y`, `x is one of (a, b)`, `x is not one of (a, b)`; `x is a Number`, `x is not a (String | Symbol)`; `x is present`; `d has field [[Get]]`, `O has slot [[Call]]`, `O has method [[Construct]]`, and `has no …`; `xs contains x`, `xs does not contain x`; `some r in rs satisfies (c)` (its steps can use `r`), `every …`, `exactly one …`; `a < b`, `<=`, `>`, `>=`, `=`, `!=` on mathematical values; ``n derives ⟨Statement : LabelledStatement⟩``; `not`, `and`, `or`, `if a then b`, with parentheses; `#isFinite(x)`, a predicate.

`and` and `or` are decided from the left and stop when they are.

## Types

Words name a type (`language value`, `nonnegative integer`, `Property Descriptor`, `Realm Record`, `ordinary object`); `T | U` is either; `List of T`, `nonempty List of T`; `normal(T)`, `throw`, `return`, `break`, `continue`, `abrupt` are completions; `Record { [[K]]: T }`; `closure(T, U): V` is an Abstract Closure with those parameters and that result; `T except U`; `integer from 2 to 36`, and `integral Number from +0𝔽 to below @msPerDay` without the upper bound; `Object with slot [[S]]`; `|FormalParameters|` is a Parse Node; `~unused~`, `undefined` and other values are the type with that one value; `anything`.

## Early errors

`error if c` is “It is a Syntax Error if c.”, `x must cover |N|` a cover grammar's rule (§5.1.4), `when c: rule` a rule that depends on a condition, `rules of ⟨A : B⟩` the rules of another alternative.

## Primitives

What the standard says in prose is one primitive each: `#name(…)` in an expression is a `Prim` of `lean/Ecma/Notation/Prim.lean`, in a condition a `Pred`, as a step an `Action`. There, each has the sentence it stands for and its clause as its documentation, and the machine gives its meaning (spec 011 FR2). There is no other way to say something in prose: a sentence that fits no phrase stays `untranscribed`.

`|A[+B]|` is a nonterminal of its own (§5.1.5.4), and our Parse Nodes do not say with which arguments they were made. For `#itemsIn(symbol |A[+B]|, node)` the generator takes the production that has `A[+B]` on its right-hand side, and makes an operation that looks for the `|A|` among the children of its nodes. Where the grammar alone does not tell the arguments, as in `C[B] : A[?B]`, it refuses the step.

## The phrasebook

`phrasebook.txt` is the only place where English gets a meaning (spec 010 FR3). An entry is a pattern in the notation and, under it, the words that stand for it:

```text
#stringConcat($xs...)
  the string-concatenation of $xs{,and}

$op of $n
  $op of $n:single
  the $op of $n:single {the}
```

The first wording is the usual one. Another has a label, and the words file says where it is used: `sec-isstrict 1 1 2=the` is clause, item, step, and the part of the step's term whose wording it is. Of several entries that fit, the most specific pattern gives the usual words.

A place is `$x`. After a colon it can have a category: `$x:sum` takes a sum or something narrower. Categories are levels of precedence, so that “_a_ + _b_ × _c_” reads one way: `expr`, `sum`, `product`, `power`, `prefix`, `single`, `atom` for expressions; `cond`, `either`, `both`, `test` for conditions; `type`, `onetype`, `kind` for types. A phrase that ends in a place takes as much as fits there. `$x:Step` starts with a capital letter. `$xs{,}`, `$xs{,and}`, `$xs{,or}` are lists, `$xs{, and}` and `$xs{, or}` those with the word before every item, `$xs{•}` one with a line for each item, `$xs{¶}` the rows of a table. `a(n)` is “a” or “an” by the word after it. `@child($n, 2)` is a pattern for what has no notation of its own, by the name of its constructor. `{unread}` marks words that are printed for a pattern but are read as something else first.

A name for a type is a line `name | one | several` under `[typenames]`, or `name` alone when these are “a name” and “names”. What the type is, when the generator does not know the name, stands behind it: `month code = String`, `hat | the hat | hats | String`. `[claims]` lists the assertions that a run can not check, `[host]` the host-defined operations that the text asks for in passing, `[parents]` which schema of Records extends which, `[created]` the internal slots that a kind of object is created with, where no table lists them, `[forms]` the fields and slots that only a sentence gives to Records, values and objects, `[members]` what tables list the members of that is no type. `[asides]` lists what can follow a sentence for the reader only, such as `" (see {x})."`, where `{x}` is a reference to a clause. `[remarks]` lists the sentences about built-in objects that say nothing the data needs, by how they start, or whole clauses, `#sec-…`: any other sentence there has to be a fact.

`[tables]` lists the tables that steps look something up in, with the columns that they need: `table-x: 1 3`. With more than two of them, or with `by name` behind them, steps name the columns.

`[operations]` has operations of our own, in the notation, for words whose meaning needs steps, by the clause with those words: “If _R_ contains any |GroupName|” asks for the pattern that an object was made from. They are generated into `Clauses/OwnOperations.lean`. `[implementation]` has the steps of the operations that the text leaves to an implementation, by their clause and with the header that the text gives them.

`[prose]` is for the built-in functions that the standard describes in a sentence instead of steps: the pattern has the steps that the sentence means, with `;` between them. A function without steps and without such a sentence is in the notation as `untranscribed`, so that its object is there and a call of it stops as unsupported. Where the sentence comes after steps that do not end with a result, it is a fact of the function, `where result(#localeCompare(S, thatValue))`: the last step. Every algorithm that gives a result has to give one wherever its steps end.

**One reading.** The words of a line must have exactly one reading; `draft` refuses a line with several, and `gen --check` reads the standard's text again and compares what it reads with the transcription. Without that, two constructs with the same words could be mixed up and still print the right text. A wording without any place says what exactly that text means, as a whole, and no other reading of it counts. A line with more readings than can be looked at is refused too.

**No call the text does not make.** A meaning that calls an operation of the standard has its name in the words; the few that do not are listed under `[unnamed]`, each with what the words say. “Create own properties” is not a call of DefinePropertyOrThrow. A place that a meaning uses twice can not hold a call: “the A of _x_ has two different entries” would evaluate it twice, and two evaluations give two sets of Records. `some xs in « A of x » satisfies (…)` names the one result.

**Nothing is lost.** A new phrase can make a line unreadable that was read before. `draft --write` writes nothing when a clause would have less than it has; `--lose` writes it all the same.

**Words by their place.** Where the terms of a later text do not let us write its words down, its phrasebook has the place where they stand instead, and `gen` takes them from the pinned source:

```text
let $x = #floor($q)
  @sec-round:12.4-61 $x=9 $x=42 $q=48-60 #7c0361be6c297fee {largest}
```

That is line 12 of the clause, counted from its opening tag in the file that has this tag, and there the characters 4 to 61, with `$x` in the place of the 9th and the 42nd, and `$q` in that of the 48th to the 60th. The number at the end is made of the words, so that `gen` refuses a meaning whose words have changed. Several lines are one with a space between them: `@sec-round:12-14.4-161`. A place can stand wherever words do, also under `[typenames]` and `[asides]`.

- `notation places --edition <name> <file>` takes a phrasebook with words and prints it by places. For each wording it takes the first place in the text that has it.
- `notation words --edition <name>` prints the phrasebook of a text with the words at its places, to read it or to add to it.

## The layout

A layout is the standard's text with a hole for each transcribed piece, in order: `{{header}}`, `{{for}}`, `{{skip}}`, `{{param}}`, `{{use}}`, `{{steps}}`, `{{prose}}` for the steps that a paragraph says, `{{grammar}}`, `{{rules}}`, `{{rule}}`, `{{error}}` and `{{more}}` for its further lines, `{{value}}` for a rule written “The MV of … is …”, `{{property}}` for the path in a heading, `{{fact}}`, `{{table}}`, `{{key}}` for the first cell of a row and `{{cell}}` for another; `{{cell same}}` says that the next cells of the row are those above, which are as high as both rows, `{{cell under=1}}` that the first cell of the row is the one above it, `{{cell words}}` that it has a calculation, and `{{cell empty}}` that nothing is in the next one. `{{equation}}` is an equation, `{{fact 7 9}}` a sentence whose first line has seven words and whose second has nine. The table with the cases of an algorithm is after `{{steps}}`: `{{key}}` is the type of a case, `{{cell}}` its step as a sentence, and `{{cell steps}}` its steps as an algorithm. `{{clause <id>}}` stands for a subclause with files of its own. Some holes have options for how the source is written: `{{rule block}}`, `{{grammar keep=A}}`, `{{header flat open}}` for parameters that are no deeper than the name and the last without a comma. Every part of every item has to be in exactly one hole.

In a words file, ` @declared="x"` after the labels gives the attributes of a step, ` ~ (see …)` what follows it for the reader only, and ` %tbody` how the table under it is written, or ` %rows=4,2,comma` a Record with a line for each field: how much deeper than the step these are, and the line that ends it, and whether the last has a comma.

## Sentences outside the lists

Definitions, requirements and other paragraphs that are no data have a mark in the layout that says what makes them true here (spec 010 FR12):

```text
<p>{{= Ecma.Terms.object, Ecma.Property}}Each instance of the <dfn>Object type</dfn> …</p>
```

| Mark | What it says |
|---|---|
| `Ecma.Terms.object, Ecma.Property` | These definitions, theorems, constructors or fields of our Lean, by their whole names. |
| `steps`, `steps sec-toobject` | The steps of the clause do it, or those of the clauses that are named. |
| `data`, `data table-x` | The data of the clause says it, or that of the clauses and tables that are named. |
| `words the ASCII word characters` | The phrasebook says what these words mean, and every step that has them is read so. |
| `text ecma402#sec-number.prototype.tolocalestring` | Another input has it. |
| `choice`, `choice sec-math.random` | It leaves something open, and `docs/open-points.md` has the section. |
| `issue descriptions-in-tables` | The text says something else elsewhere, so not all of the sentence is true here. The page of `docs/spec-issues/` with that name says what is not. |
| `reader` | It only tells the reader something. |
| `head` | It only introduces what stands under it, which has its own units. |
| `out <reason>` | It is not to be done; the reasons are a list in `crates/notation/src/marks.rs`. |

Several can stand behind each other with `; `. The last three stand alone. Every word of a clause is in a unit, but for headings, notes and examples: `gen --check` tells of others. Words beside data need a mark too, in front of it: `<dd>{{= Ecma.Machine.Realm.functionMethods}}{{for}} (when the method is present)</dd>`. The words in a table that is data are units by their cells, `sec-cyclic-module-records/table-1/cell-7-3` in row 7 and column 3, with the mark behind the tag: `<td>{{= steps sec-parsemodule}}`. A sentence that means the same wherever it stands has its mark in the phrasebook's `[sentences]`: a line with the mark, and the words under it, where `…` is any text without a tag and `{x}` a reference. The mark can have `{x}` too, for the id that is referred to: `data {x}`.

These take a later text with `--edition <name>`:

- `notation units [<unit or clause> …]` prints units with what they wait for, their mark and their words; `--lean` adds what the mark names.
- `notation mark <file>` writes marks into the layouts, from lines `<unit> <mark>`.
- `notation read --by <lane> <unit or clause> …` says that the lane has read them. Until then the units wait for "a second reader". `readings.txt` has a number for the words, the mark and the Lean it names; when one of them changes, the unit waits again.

## What is done, and what is not

`notation coverage --input <name>=<directory> …` counts the units of the texts that this crate reads (spec 004 FR25): ECMA-262 with the texts that add to it, and every text of the web that is pinned as a page. The names of its inputs are in `crates/notation/Cargo.toml`, and `cargo xtask coverage` calls it with all of them at once. Each unit is a line of JSON:

```text
{"text":"dom","unit":"concept-node-append","kind":"algorithm","waits":["Return the result"],"uses":["dom:concept-node-pre-insert"]}
```

- **`unit`** is the id that the text gives it. What has none is counted under its heading: `interface-element/requirement-2`.
- **`kind`** is `algorithm` for a list of steps, `definition`, `requirement` for a paragraph outside a list that says what must be, `table`, `production`, `structure` for a block of IDL and for the table of a property or an element, and `data` for a style sheet. `prose` is every other paragraph, item or loose sentence. It can define something without a word that says so (“The supported property names are …”), or only tell the reader something, and nobody has looked at it yet: `cargo xtask coverage` counts these apart. Whoever does look makes it a definition or a requirement, or says why it is neither. Notes, examples, indexes and informative sections have no units.
- **`waits`** has the constructs that hold the unit back, with names, values and numbers taken out, so that equal ones add up over all texts. A unit without any is transcribed.
- **`uses`** has what it calls. In a text of the web these are the definitions that its steps link to. In ECMA-262 they come from the transcription, by name (`crates/notation/src/clauses.rs`): the unit with the steps of an operation, every unit with rules of a syntax-directed operation, every one that defines a method or an internal method with that name, whatever has it, and the unit of a table, a constant, an intrinsic object or a production. A name that no unit defines is an error. What an operation of our own calls (`[operations]`), its callers call. The words of a unit mean the text's definitions as well: it uses those of the terms that it has (`<dfn>`, in all its `variants`, the longest one that stands there), those of the operations that its words name with arguments, and what its references lead to.
- **`excluded`** has the reason why something that looks like a unit is none: a block is code for the reader, or a list of steps is no algorithm, because its section says that it is informative, says what has changed, or has what W3C asks of the text itself. When an algorithm that is to be done calls it, it is one.

ECMA-262 says of some sections that they are not normative (§12.10.2, §12.10.3, §16.2.1.6.2), and marks only one of its annexes as normative (B). What is in the others is `excluded` with that reason. Of §4 it says that it “contains a non-normative overview”, but its subclauses define terms, so they count.

A unit of ECMA-262 is done when its place in the layout is a hole: `gen --check` puts the transcription there and compares the whole with the text, byte for byte. The texts of the web have no transcription yet, so all of their units wait.

`crates/notation/src/whatwg.rs` reads a page of the WHATWG, the W3C or the Khronos Group into its lists of steps, definitions and other parts, and `library.rs` finds the pages that are pinned and names each link by the definition that it leads to: `dom#concept-node`, whichever address of that text the link has. The addresses are those of W3C's list of the web's specifications (`browser-specs`).

## The generated Lean

`Ecma.Gen.<Edition>.Program.program` is an `Ecma.Notation.Program` (`lean/Ecma/Notation/Program.lean`): productions, algorithms, syntax-directed operations, early errors, schemas of Records, what tables list of Records and objects (`members`, `abstractMethods`), internal methods, tables, intrinsic objects, well-known symbols and the global object's properties. Every name in it is a number, the name's bytes read as one (`n%"ToBoolean"`), so it does not move when something is added, and the tables are balanced search trees that Lean's kernel can evaluate (spec 011 FR14).

**With Annex B.** `Ecma.Gen.<Edition>.AnnexB` has `productions`, `earlyErrors` and `program` once more, for the standard with Annex B in it: its productions, rules, early errors and algorithms take the place of those for the same alternative or of the same name, and its objects and properties are added. Only what differs is defined in that namespace. An alternative that the annex adds comes after the others of its production, so their ids stay. Text that “only applies when parsing non-strict code” is an early error for those alternatives, and `asBlocks` says which of them are “processed as if” a function declaration were alone in a block (B.3.3). A profile chooses one of the two programs (spec 012 FR9).

**With later texts.** The program with Annex B also has the texts that came after the edition. What is new in one is in modules of its own, `AnnexB/<Text>/<Clause>.lean`; what takes the place of something in the edition is where that is, so that the properties of an object keep their order.

The id of an algorithm is its name; a method has its owner in front (`Declarative Environment Record.HasBinding`, `ordinary object.[[Get]]`), a rule its operation and alternative (`BoundNames@LexicalDeclaration.1`), and a built-in function is between percent signs (`%Promise.prototype.then%`). A step has its place, packed: step 3.a.ii is `0x030102`; a step on the line of an `if` has 0 as its last digit.
