import PEG.Basic

/-! The single-target, unscoped calculus from EPEG/Core.lean (933552dd).
A template's extra leaf is a snapshot γ(A). A parser's extra leaf is a
zero-width write μ(A,u). Both share the ordinary parsing and binding syntax. -/
namespace PEG.Extension

inductive Tree (α : Type) where
  | empty
  | term (c : Terminal)
  | call (name : Nonterminal)
  | seq (left right : Tree α)
  | choice (left right : Tree α)
  | neg (body : Tree α)
  | bind (body : Tree α) (target : Nonterminal)
  | extra (a : α)
  deriving DecidableEq

abbrev Template := Tree Nonterminal
abbrev Expr := Tree (Nonterminal × Template)
abbrev Rules := Nonterminal → Expr

def Expr.write (name : Nonterminal) (u : Template) : Expr := .extra (name, u)
def Template.snapshot (name : Nonterminal) : Template := .extra name

/-- An extensional representation of overriding the first-match production list. -/
def install (g : Rules) (target : Nonterminal) (body : Expr) : Rules :=
  fun n => if n = target then body else g n

def literal : List Terminal → Expr
  | [] => .empty
  | c :: cs => .seq (.term c) (literal cs)

/-- Read each snapshot once in the pre-write grammar. Calls inside a copied
body are still live. Writes inside a copied body run only when it is parsed. -/
def resolve (g : Rules) : Template → Expr
  | .empty => .empty
  | .term c => .term c
  | .call n => .call n
  | .seq l r => .seq (resolve g l) (resolve g r)
  | .choice l r => .choice (resolve g l) (resolve g r)
  | .neg e => .neg (resolve g e)
  | .bind e n => .bind (resolve g e) n
  | .extra n => g n

/-- Failure carries no state. Retrying an alternative uses its entry grammar.
Success records both pieces of the input to make the progress argument explicit. -/
inductive Result where
  | fail
  | hit (matched rest : List Terminal) (rules : Rules)

inductive Step : Rules → Expr → List Terminal → Result → Prop where
  | empty : Step g .empty x (.hit [] x g)
  | termHit : Step g (.term c) (c :: cs) (.hit [c] cs g)
  | termMiss : c ≠ d → Step g (.term c) (d :: ds) .fail
  | termEnd : Step g (.term c) [] .fail
  | call : Step g (g n) x o → Step g (.call n) x o
  | seqHit : Step g l x (.hit p y g₁) → Step g₁ r y (.hit q z g₂) →
      Step g (.seq l r) x (.hit (p ++ q) z g₂)
  | seqMissLeft : Step g l x .fail → Step g (.seq l r) x .fail
  | seqMissRight : Step g l x (.hit p y g₁) → Step g₁ r y .fail → Step g (.seq l r) x .fail
  | choiceHit : Step g l x (.hit p y g₁) → Step g (.choice l r) x (.hit p y g₁)
  | choiceNext : Step g l x .fail → Step g r x o → Step g (.choice l r) x o
  | negHit : Step g e x .fail → Step g (.neg e) x (.hit [] x g)
  | negMiss : Step g e x (.hit p y g₁) → Step g (.neg e) x .fail
  | bindHit : Step g e x (.hit p y g₁) →
      Step g (.bind e n) x (.hit p y (install g₁ n (literal p)))
  | bindMiss : Step g e x .fail → Step g (.bind e n) x .fail
  | write : Step g (.extra (n, u)) x (.hit [] x (install g n (resolve g u)))

/-- A finite derivation fixes the match, the leftover input, and all productions. -/
theorem Step.deterministic (h : Step g e x o) (h' : Step g e x o') : o = o' := by
  induction h generalizing o' <;> cases h' <;> grind

end PEG.Extension
