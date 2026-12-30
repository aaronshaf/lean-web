# What the text says of its own grammars

**Clause**: ES2026 §5.1.3 The Numeric String Grammar and §5.1.5.8 [no |LineTerminator| here].

**What the text says.** Of the productions with three colons:

> It has as its terminal symbols |SourceCharacter|, and is used for translating Strings into numeric values starting from the goal symbol |StringNumericLiteral| […]. Productions of the numeric string grammar are distinguished by having three colons “:::” as punctuation, and are never used for parsing source text.

And of line terminators:

> Unless the presence of a |LineTerminator| is forbidden by a restricted production, any number of occurrences of |LineTerminator| may appear between any two consecutive tokens in the stream of input elements without affecting the syntactic acceptability of the script.

**The problem.**

- Two more grammars have three colons: that of a BigInt in a String, which starts from |StringIntegerLiteral| (§7.1.14.1), and that of the offset of a time zone (§21.4.1.33). An offset is no numeric value, and neither starts from |StringNumericLiteral|. Nor does `parseFloat`, which reads its String as a |StrDecimalLiteral| (§19.2.4). That none of these productions is used for parsing source text is so for all of them.
- A line terminator can make a text acceptable that is not without it. By the first rule of §12.10.1 a semicolon is inserted before a token that the grammar does not allow when a line terminator stands in front of it: `a b` is no script, and `a` and `b` on two lines are one. No restricted production has a part in it. What §12.3 says is so: “line terminators may occur between any two tokens, but there are a few places where they are forbidden by the syntactic grammar”.

**A program.**

```js
const parses = (text) => { try { Function(text); return true; } catch { return false; } };
print(parses("a b"), parses("a\nb"), parses("{ 1 2 } 3"), parses("{ 1\n2 } 3"));
print(parses("a + b"), parses("a\n+\nb"), parses("return a"), parses("return\na"));
print(parses("throw a"), parses("throw\na"));
```

**What the transcription does.** What the rules of §12.10 say. The three grammars with three colons are apart from the grammars of source text, and `EcmaParse.Grammar.ConventionsTest.numeric_strings_are_apart` says so.

**What engines do.** All three print `false true false true`, `true true true true` and `true false`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** The draft of Dec 23 2026 has a section on “Runtime Grammars” in the place of §5.1.3, which names all three. It has the sentence about line terminators as it was. We searched the web by keyword and found nothing about that one.
