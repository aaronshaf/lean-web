import Ecma.Gen.Es2026.Productions
import EcmaParse.Meta.CompileGrammar

/-!
# ES2026's syntactic grammar, compiled

The goal symbols are those that algorithms parse source text with, and the nonterminals of the
supplemental grammars, which the cover grammars are parsed again as (§5.1.4).
-/

namespace EcmaParse.Es2026
open Ecma.Notation

set_option maxRecDepth 1000000 in
compile_grammar syntactic := Ecma.Gen.Es2026.productions, .tokens,
  [(n%"Script", 0), (n%"Module", 0),
   -- CreateDynamicFunction (§20.2.1.1.1): bodies, parameters [Yield, Await], and the whole function
   (n%"FunctionBody", 0), (n%"GeneratorBody", 0), (n%"AsyncFunctionBody", 0),
   (n%"AsyncGeneratorBody", 0), (n%"FormalParameters", 0), (n%"FormalParameters", 1),
   (n%"FormalParameters", 2), (n%"FormalParameters", 3), (n%"FunctionExpression", 0),
   (n%"GeneratorExpression", 0), (n%"AsyncFunctionExpression", 0),
   (n%"AsyncGeneratorExpression", 0),
   -- supplemental grammars, with every value of [Yield, Await]
   (n%"ParenthesizedExpression", 0), (n%"ParenthesizedExpression", 1),
   (n%"ParenthesizedExpression", 2), (n%"ParenthesizedExpression", 3),
   (n%"ArrowFormalParameters", 0), (n%"ArrowFormalParameters", 1), (n%"ArrowFormalParameters", 2),
   (n%"ArrowFormalParameters", 3), (n%"AssignmentPattern", 0), (n%"AssignmentPattern", 1),
   (n%"AssignmentPattern", 2), (n%"AssignmentPattern", 3), (n%"AsyncArrowHead", 0)]

end EcmaParse.Es2026
