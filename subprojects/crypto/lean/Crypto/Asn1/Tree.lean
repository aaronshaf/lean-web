import Crypto.Asn1.Grammar
import Crypto.Asn1.Lexical

/-!
# Trees of a grammar

What a text is by the productions of a grammar: a node says which alternative of which production it is, with what each symbol of it gives,
and its leaves are the items of the text (X.680, 5.2 and 5.3). `Tree.fits` says whether a tree is one of a grammar, and `fits_derives` that
its answer is right, so that nobody has to believe whoever made the tree.
-/

namespace Crypto.Asn1

inductive Tree where
  | item (token : Token)
  | node (name : String) (alternative : Nat) (parts : List Tree)
deriving Repr, Inhabited

mutual
/-- The items of a tree from left to right. -/
def Tree.tokens : Tree → List Token
  | .item token => [token]
  | .node _ _ parts => Tree.tokensOfAll parts

def Tree.tokensOfAll : List Tree → List Token
  | [] => []
  | tree :: more => tree.tokens ++ Tree.tokensOfAll more
end

/-- A grammar without shorthands: its productions, and which items the names are that none of them has. -/
structure Grammar where
  productions : List Production
  /-- Whether an item is an instance of a lexical item. -/
  isA : Item → String → Bool

def Grammar.find? (g : Grammar) (name : String) : Option Production :=
  g.productions.find? (·.name == name)

/-- Whether an item is what a symbol asks for, where that is an item: the characters of a sign, a reserved word, or a lexical item. -/
def Grammar.takes (g : Grammar) (symbol : Symbol) (token : Token) : Bool :=
  match symbol with
  | .sign characters => match token.item with
    | .sign own | .name own => own == characters
    | _ => false
  | .word word => token.item == .name word
  | .name name => (g.find? name).isNone && g.isA token.item name
  | _ => false

mutual
/-- Trees that are what a symbol asks for. -/
inductive Derives (g : Grammar) : Symbol → Tree → Prop where
  | item (symbol : Symbol) (token : Token) : g.takes symbol token = true → Derives g symbol (.item token)
  | node (own : Production) (i : Nat) (symbols : List Symbol) (parts : List Tree) :
    g.find? own.name = some own → own.alternatives[i]? = some symbols → DerivesAll g symbols parts →
      Derives g (.name own.name) (.node own.name i parts)

/-- Trees that are what symbols ask for, one behind the other. `empty` asks for none (X.680, 12.7), and `&` for nothing before the next item
(X.680, 5.4). -/
inductive DerivesAll (g : Grammar) : List Symbol → List Tree → Prop where
  | nil : DerivesAll g [] []
  | empty (symbols : List Symbol) (parts : List Tree) : DerivesAll g symbols parts → DerivesAll g (.name "empty" :: symbols) parts
  | near (symbols : List Symbol) (parts : List Tree) :
    (Tree.tokensOfAll parts).head?.all Token.isNear = true → DerivesAll g symbols parts → DerivesAll g (.near :: symbols) parts
  | cons (symbol : Symbol) (symbols : List Symbol) (tree : Tree) (parts : List Tree) :
    Derives g symbol tree → DerivesAll g symbols parts → DerivesAll g (symbol :: symbols) (tree :: parts)
end

mutual
/-- Whether a tree is what a symbol asks for. -/
def Tree.fits (g : Grammar) (symbol : Symbol) : Tree → Bool
  | .item token => g.takes symbol token
  | .node name i parts => symbol == .name name && match g.find? name with
    | some own => own.name == name && match own.alternatives[i]? with
      | some symbols => Tree.fitAll g symbols parts
      | none => false
    | none => false

def Tree.fitAll (g : Grammar) : List Symbol → List Tree → Bool
  | [], parts => parts.isEmpty
  | symbol :: symbols, parts =>
    if symbol == .name "empty" then Tree.fitAll g symbols parts
    else if symbol == .near then (Tree.tokensOfAll parts).head?.all Token.isNear && Tree.fitAll g symbols parts
    else match parts with
      | tree :: more => tree.fits g symbol && Tree.fitAll g symbols more
      | [] => false
end

mutual
theorem fits_derives (g : Grammar) (symbol : Symbol) (tree : Tree) (h : tree.fits g symbol = true) : Derives g symbol tree := by
  match tree with
  | .item token => exact .item symbol token (by simpa [Tree.fits] using h)
  | .node name i parts =>
    simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hs, h⟩ := h
    subst hs
    split at h
    · rename_i own hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hname, h⟩ := h
      subst hname
      split at h
      · rename_i symbols halt
        exact .node own i symbols parts hfind halt (fitAll_derives g symbols parts h)
      · simp at h
    · simp at h
termination_by (sizeOf tree, 0)
decreasing_by all_goals simp_wf; all_goals (first | (subst_vars; simp; omega) | (simp; omega) | omega)

theorem fitAll_derives (g : Grammar) (symbols : List Symbol) (parts : List Tree) (h : Tree.fitAll g symbols parts = true) :
    DerivesAll g symbols parts := by
  match symbols, parts with
  | [], parts =>
    simp only [Tree.fitAll, List.isEmpty_iff] at h
    subst h
    exact .nil
  | symbol :: symbols, [] =>
    unfold Tree.fitAll at h
    split at h
    · rename_i he
      have he := eq_of_beq he
      subst he
      exact .empty symbols [] (fitAll_derives g symbols [] h)
    · split at h
      · rename_i he
        have he := eq_of_beq he
        subst he
        simp only [Bool.and_eq_true] at h
        exact .near symbols [] h.1 (fitAll_derives g symbols [] h.2)
      · simp at h
  | symbol :: symbols, tree :: more =>
    unfold Tree.fitAll at h
    split at h
    · rename_i he
      have he := eq_of_beq he
      subst he
      exact .empty symbols (tree :: more) (fitAll_derives g symbols (tree :: more) h)
    · split at h
      · rename_i he
        have he := eq_of_beq he
        subst he
        simp only [Bool.and_eq_true] at h
        exact .near symbols (tree :: more) h.1 (fitAll_derives g symbols (tree :: more) h.2)
      · simp only [Bool.and_eq_true] at h
        exact .cons symbol symbols tree more (fits_derives g symbol tree h.1) (fitAll_derives g symbols more h.2)
termination_by (sizeOf parts, symbols.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.right _ (by omega)
    | exact Prod.Lex.left _ _ (by omega)
end

end Crypto.Asn1
