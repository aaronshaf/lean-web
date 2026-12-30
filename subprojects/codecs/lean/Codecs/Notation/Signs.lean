import Codecs.Notation.Tree

/-!
# The signs of a tree

What a text writes for a tree, sign by sign: names, numbers and marks. The suite `codecs/notation` compares these with the signs of the text, so that
nothing on the way from the page to here loses anything (spec 068 FR21). Numbers are written in decimal digits, however the text has them.
-/

namespace Codecs.Notation

def Before.sign : Before → String
  | .minus => "-" | .not => "!" | .flip => "~"

def Between.sign : Between → String
  | .times => "*" | .over => "/" | .mod => "%" | .real => "÷"
  | .plus => "+" | .minus => "-"
  | .left => "<<" | .right => ">>"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
  | .eq => "==" | .ne => "!="
  | .bitAnd => "&" | .bitXor => "^" | .bitOr => "|"
  | .and => "&&" | .or => "||"

def Assign.sign : Assign → String
  | .is => "=" | .plus => "+=" | .minus => "-=" | .times => "*="
  | .bitOr => "|=" | .bitAnd => "&=" | .bitXor => "^=" | .left => "<<=" | .right => ">>="

/-- `12.5` for the digits 125 with one place. -/
def withPoint (digits places : Nat) : String :=
  let all := (toString digits).toList
  let all := List.replicate (places + 1 - all.length) '0' ++ all
  String.ofList (all.take (all.length - places) ++ '.' :: all.drop (all.length - places))

mutual
/-- The signs of an expression, in front of others. -/
def Expr.signs : Expr → List String → List String
  | .num n, rest => toString n :: rest
  | .decimal digits places, rest => withPoint digits places :: rest
  | .name x, rest => x :: rest
  | .at a i, rest => a.signs ("[" :: i.signs ("]" :: rest))
  | .call f all, rest => f :: "(" :: Expr.signsOf all (")" :: rest)
  | .paren e, rest => "(" :: e.signs (")" :: rest)
  | .before m e, rest => m.sign :: e.signs rest
  | .between m a b, rest => a.signs (m.sign :: b.signs rest)
  | .after e up, rest => e.signs ((if up then "++" else "--") :: rest)
  | .choice c a b, rest => c.signs ("?" :: a.signs (":" :: b.signs rest))
  | .list all, rest => "{" :: Expr.signsOf all ("}" :: rest)
  | .set a b, rest => a.signs ("=" :: b.signs rest)
  | .there e, rest => "there" :: e.signs rest
  | .every e, rest => "every" :: e.signs rest
/-- The signs of several, with commas between them. -/
def Expr.signsOf : List Expr → List String → List String
  | [], rest => rest
  | [e], rest => e.signs rest
  | e :: f :: all, rest => e.signs ("," :: Expr.signsOf (f :: all) rest)
end

/-- The mark of a syntax element that is read is part of the sign of its name. -/
def marked : List String → List String
  | [] => []
  | x :: rest => ("@" ++ x) :: rest

def Output.signs (o : Output) (rest : List String) : List String :=
  (if o.merged then "+>" else "->") :: (o.name.toList ++ ":" :: o.to.signs rest)

mutual
def Stmt.signs : Stmt → List String → List String
  | .skip, rest => rest
  | .read e how, rest => marked (e.signs (match how with | some how => how.signs rest | none => rest))
  | .assign a m b, rest => a.signs (m.sign :: b.signs rest)
  | .step e, rest => e.signs rest
  | .block all, rest => "{" :: Stmt.signsOf all ("}" :: rest)
  | .branch c yes no, rest => "if" :: "(" :: c.signs (")" :: yes.signs (match no with | .skip => rest | _ => "else" :: no.signs rest))
  | .whileLoop c body, rest => "while" :: "(" :: c.signs (")" :: body.signs rest)
  | .doLoop body c, rest => "do" :: body.signs ("while" :: "(" :: c.signs (")" :: rest))
  | .forLoop first c next body, rest => "for" :: "(" :: first.signs (";" :: c.signs (";" :: next.signs (")" :: body.signs rest)))
  | .give (some e), rest => "return" :: e.signs rest
  | .give none, rest => "return" :: rest
  | .leave, rest => "break" :: rest
  | .invoke process inputs outputs, rest =>
    "invoke" :: process :: "(" :: Expr.signsOf inputs (")" :: outputs.foldr Output.signs rest)
  | .require e, rest => "require" :: e.signs rest
  | .forget e, rest => "forget" :: e.signs rest
  | .copy a b, rest => "copy" :: a.signs ("=" :: b.signs rest)
  | .said place all, rest => "said" :: place :: "{" :: Stmt.signsOf all ("}" :: rest)
def Stmt.signsOf : List Stmt → List String → List String
  | [], rest => rest
  | s :: all, rest => s.signs (Stmt.signsOf all rest)
end

/-- `name( a, b ) { … }` -/
def Function.signs (f : Function) : List String :=
  f.name :: "(" :: f.parameters.intersperse "," ++ ")" :: "{" :: Stmt.signsOf f.body ["}"]

/-- The numbers of a row, each of `bits` bits, the first in the lowest. -/
def unpack (bits : Nat) (least : Int) : (count : Nat) → (row : Nat) → List Int
  | 0, _ => []
  | count + 1, row => ((row % 2 ^ bits : Nat) + least) :: unpack bits least count (row >>> bits)

/-- As many numbers as the sizes of a table ask for, from its rows. -/
def unpackAll (bits : Nat) (least : Int) : (count : Nat) → (rows : List Nat) → List Int
  | _, [] => []
  | count, row :: rows => unpack bits least (min count 64) row ++ unpackAll bits least (count - 64) rows

/-- A number as an expression: the notation has no sign for one below zero but the minus before it. -/
def Expr.ofInt (n : Int) : Expr := if n < 0 then .before .minus (.num n.natAbs) else .num n.natAbs

/-- Cut a list into parts of this length. -/
def parts {α : Type} (length : Nat) : (count : Nat) → List α → List (List α)
  | 0, _ => []
  | count + 1, all => all.take length :: parts length count (all.drop length)

/-- Rows of rows, by their sizes, the outermost first. -/
def nested : (sizes : List Nat) → List Expr → Expr
  | [], all => (all.head?).getD (.list [])
  | [_], all => .list all
  | size :: sizes, all => .list ((parts (sizes.foldl (· * ·) 1) size all).map (nested sizes))

def Values.expr : Values → Expr
  | .written all => all
  | .numbers sizes bits least rows => nested sizes ((unpackAll bits least (sizes.foldl (· * ·) 1) rows).map Expr.ofInt)

/-- `name[ a ][ b ] = { … }` -/
def Table.signs (t : Table) : List String :=
  t.name :: t.sizes.foldr (fun size rest => "[" :: size.signs ("]" :: rest)) ("=" :: t.values.expr.signs [])

end Codecs.Notation
