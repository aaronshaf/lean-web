import Ecma.Notation.Name

/-!
# The goal symbols that ES2026's grammars are compiled for

Each with its grammatical parameters, as the bits of a number. The grammars with Annex B have the same ones.
-/

namespace EcmaParse.Es2026
open Ecma

/-- The goal symbols of the lexical grammar (§12), the input elements that are not tokens, and the
nonterminals that the syntactic grammar uses as tokens. -/
def lexicalGoals : List (Name × Nat) :=
  [(n%"InputElementDiv", 0), (n%"InputElementRegExp", 0),
   (n%"InputElementRegExpOrTemplateTail", 0), (n%"InputElementTemplateTail", 0),
   (n%"InputElementHashbangOrRegExp", 0),
   (n%"WhiteSpace", 0), (n%"LineTerminator", 0), (n%"Comment", 0), (n%"HashbangComment", 0),
   (n%"IdentifierName", 0), (n%"PrivateIdentifier", 0), (n%"NullLiteral", 0),
   (n%"BooleanLiteral", 0), (n%"NumericLiteral", 0),
   (n%"StringLiteral", 0), (n%"RegularExpressionLiteral", 0), (n%"NoSubstitutionTemplate", 0),
   (n%"TemplateHead", 0), (n%"TemplateMiddle", 0), (n%"TemplateTail", 0)]

/-- The goal symbols that algorithms parse source text with, and the nonterminals of the supplemental
grammars, which the cover grammars are parsed again as (§5.1.4). -/
def sourceGoals : List (Name × Nat) :=
  [(n%"Script", 0), (n%"Module", 0),
   -- CreateDynamicFunction (§20.2.1.1.1): bodies, parameters [Yield, Await], and the whole function
   (n%"FunctionBody", 0), (n%"GeneratorBody", 0), (n%"AsyncFunctionBody", 0),
   (n%"AsyncGeneratorBody", 0), (n%"FormalParameters", 0), (n%"FormalParameters", 1),
   (n%"FormalParameters", 2), (n%"FormalParameters", 3), (n%"FunctionExpression", 0),
   (n%"GeneratorExpression", 0), (n%"AsyncFunctionExpression", 0),
   (n%"AsyncGeneratorExpression", 0),
   -- the name in the text of a function that is not written in the program (§20.2.3.5)
   (n%"PropertyName", 0),
   -- supplemental grammars, with every value of [Yield, Await]
   (n%"CallMemberExpression", 0), (n%"CallMemberExpression", 1), (n%"CallMemberExpression", 2),
   (n%"CallMemberExpression", 3), (n%"ParenthesizedExpression", 0), (n%"ParenthesizedExpression", 1),
   (n%"ParenthesizedExpression", 2), (n%"ParenthesizedExpression", 3),
   (n%"ArrowFormalParameters", 0), (n%"ArrowFormalParameters", 1), (n%"ArrowFormalParameters", 2),
   (n%"ArrowFormalParameters", 3), (n%"AssignmentPattern", 0), (n%"AssignmentPattern", 1),
   (n%"AssignmentPattern", 2), (n%"AssignmentPattern", 3), (n%"AsyncArrowHead", 0)]

/-- Those of the texts that came after ES2026: what `await using` is covered by, with every value of [Yield] where it has that parameter. -/
def laterSourceGoals : List (Name × Nat) :=
  sourceGoals ++ [(n%"AwaitExpression", 0), (n%"AwaitExpression", 1), (n%"AwaitUsingDeclarationHead", 0)]

/-- The goal symbols that algorithms parse a whole text with, outside of source text. Patterns have grammars of
their own. -/
def textGoals : List (Name × Nat) :=
  [-- StringToNumber (§7.1.4.1.1), StringToBigInt (§7.1.14), `parseFloat` (§19.2.4)
   (n%"StringNumericLiteral", 0), (n%"StringIntegerLiteral", 0), (n%"StrDecimalLiteral", 0),
   -- |HexDigits[~Sep]|: ParseHexOctet (§19.2.6.7), `unescape` (§B.2.1.2)
   (n%"HexDigits", 0),
   -- IsTimeZoneOffsetString (§21.4.1.33.1)
   (n%"UTCOffset", 0),
   -- “_cp_ is matched by |IdentifierStartChar|” (§12.7.1.1)
   (n%"IdentifierStartChar", 0), (n%"IdentifierPartChar", 0),
   -- “_cp_ is matched by either |DecimalDigit| or |AsciiLetter|”, “by |SyntaxCharacter|”, “by |WhiteSpace| or
   -- |LineTerminator|”: `RegExp.escape` (§22.2.5.1)
   (n%"DecimalDigit", 0), (n%"AsciiLetter", 0), (n%"SyntaxCharacter", 0), (n%"WhiteSpace", 0),
   (n%"LineTerminator", 0),
   -- the early errors of the names of groups (§22.2.1.1)
   (n%"UnicodeIDStart", 0), (n%"UnicodeIDContinue", 0)]

end EcmaParse.Es2026
