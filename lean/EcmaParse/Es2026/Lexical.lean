import Ecma.Gen.Es2026.Productions
import EcmaParse.Meta.CompileGrammar

/-!
# ES2026's lexical grammar, compiled

The goal symbols of the lexical grammar (§12), the input elements that are not tokens, and the
nonterminals that the syntactic grammar uses as tokens.
-/

namespace EcmaParse.Es2026
open Ecma.Notation

set_option maxRecDepth 1000000 in
compile_grammar lexical := Ecma.Gen.Es2026.productions, .codePoints,
  [(n%"InputElementDiv", 0), (n%"InputElementRegExp", 0),
   (n%"InputElementRegExpOrTemplateTail", 0), (n%"InputElementTemplateTail", 0),
   (n%"InputElementHashbangOrRegExp", 0),
   (n%"WhiteSpace", 0), (n%"LineTerminator", 0), (n%"Comment", 0), (n%"HashbangComment", 0),
   (n%"IdentifierName", 0), (n%"PrivateIdentifier", 0), (n%"NullLiteral", 0),
   (n%"BooleanLiteral", 0), (n%"NumericLiteral", 0),
   (n%"StringLiteral", 0), (n%"RegularExpressionLiteral", 0), (n%"NoSubstitutionTemplate", 0),
   (n%"TemplateHead", 0), (n%"TemplateMiddle", 0), (n%"TemplateTail", 0)]

end EcmaParse.Es2026
