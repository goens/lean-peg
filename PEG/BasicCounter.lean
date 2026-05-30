import PEG.Util

namespace PEG

abbrev Terminal := Char
abbrev Nonterminal := Lean.Name

inductive ParsingExpr
  | empty : ParsingExpr
  | term : Terminal → ParsingExpr
  | nonterm : Nonterminal → ParsingExpr
  | seq : ParsingExpr → ParsingExpr → ParsingExpr
  | choice : ParsingExpr → ParsingExpr → ParsingExpr
  | star : ParsingExpr → ParsingExpr -- syntactic sugar, but worth proving?
  | not : ParsingExpr → ParsingExpr
  deriving DecidableEq, Repr


structure Rule where
  nt : Nonterminal
  expr : ParsingExpr

infixl:50 " ← " => Rule.mk

structure Grammar where
  rules : List Rule
  start : ParsingExpr

instance : Membership Grammar Rule where
  mem r G := r ∈ G.rules

inductive Step {G : Grammar} :
  ParsingExpr × List Terminal → Nat × Option (List Terminal) → Prop
  | empty {x : List Terminal} : Step (.empty, x) (1, .some [])
  | term_success {a} {x} : Step (.term a, a :: x) (1, [a])
  | term_fail {a b} {x} : a ≠ b → Step (.term a, []) (1, .none) →
      Step (.term a, b :: x) (1, .none)
  | nonterm {A} {e} {x} {n} {o} : A ← e ∈ G.rules → Step (e, x) (n, o) →
      Step (.nonterm A, x) (n + 1, o)
  | seq_success {e₁ e₂} {x₁ x₂ y} {n₁ n₂} : Step (e₁, x₁ ++ x₂ ++ y) (n₁, .some x₁) →
     Step (e₂, x₂ ++ y) (n₂, .some x₂) →
     Step (.seq e₁ e₂, x₁ ++ x₂ ++ y) (n₁ + n₂ + 1, x₁ ++ x₂)
  | seq_fail₁ {e₁ e₂} {x} {n₁} : Step (e₁, x) (n₁, .none) →
     Step (.seq e₁ e₂, x) (n₁ + 1, .none)
  | seq_fail₂ {e₁ e₂} {x y} {n₁ n₂} : Step (e₁, x ++ y) (n₁, .some x) →
     Step (e₂, y) (n₂, .none) →
     Step (.seq e₁ e₂, x ++ y) (n₁ + n₂ + 1, .none)
  | choice₁ {e₁ e₂} {x y} {n₁} : Step (e₁, x ++ y) (n₁, .some x) →
     Step (.choice e₁ e₂, x ++ y) (n₁ + 1, x)
  | choice₂ {e₁ e₂} {x y} {n₁ n₂} {o} : Step (e₁, x ++ y) (n₁, .none) →
     Step (e₂, x) (n₂, o) →
     Step (.choice e₁ e₂, x) (n₁ + n₂ + 1, o)
  | star_repetition {e} {x₁ x₂ y} {n₁ n₂} : Step (e, x₁ ++ x₂ ++ y) (n₁, .some x₁) →
     Step (.star e, x₂ ++ y) (n₂, .some x₂) →
     Step (.star e, x₁ ++ x₂ ++ y) (n₁ + n₂ + 1, .some (x₁ ++ x₂))
  | star_termination {e} {x} {n₁} : Step (e, x) (n₁, .none) →
     Step (.star e, x) (n₁ +1, .some [])
  | not₁ {e} {x y} {n} : Step (e, x ++ y) (n, x) →
     Step (.not e, x ++ y) (n + 1, .none)
  | not₂ {e} {x} {n} : Step (e, x) (n, .none) →
     Step (.not e, x) (n + 1, .some [])

def StepPlus {G : Grammar} :
  ParsingExpr × List Terminal → Option (List Terminal) → Prop :=
  fun (e, x) o => ∃ n : Nat, @Step G (e, x) (n, o)

notation "ε" => ParsingExpr.empty
infixl:20 " ⟹ " => Step
infixl:20 " ⟹⁺ " => StepPlus
notation "!" => StepPlus
notation:max "!" b:40 => ParsingExpr.not b
infixl:51 ";" => ParsingExpr.seq

instance : Coe Terminal ParsingExpr where
  coe c := .term c
instance : Coe Nonterminal ParsingExpr where
  coe nt := .nonterm nt

instance : Div ParsingExpr where
  div e₁ e₂ := .choice e₁ e₂

def Grammar.get (G : Grammar) (A : Nonterminal) : ParsingExpr :=
  match G.rules.find? (·.nt == A) with
    | .some r => r.expr
    | .none => .empty
    -- TODO: underspecified, what to do in case nt is not in grammar?

def computeStep (G : Grammar) (e : ParsingExpr) (x : List Terminal) :
  Nat × Option (List Terminal) := match e with
  | .empty => (1, .some [])
  | .term a => match x with
    | [] => (1, .none)
    | b::tail => if a = b then
      (1, .some [a]) else (1, .none)
  | .nonterm A => match computeStep G (G.get A) x with
    | (n, o) => (n+1, o)
  | .seq e₁ e₂ => match computeStep G e₁ x with
    | (n₁, .none) => (n₁ + 1, .none)
    | (n₁, .some x₁) => match computeStep G e₂ (x.removePrefix x₁) with
      | (n₂, .none) => (n₁ + n₂ + 1, .none)
      | (n₂, .some x₂) => (n₁ + n₂ + 1, .some (x₁ ++ x₂))
  | .choice e₁ e₂ => match computeStep G e₁ x with
    | (n₁, .some x₁) => (n₁ + 1, .some x₁)
    | (n₁, .none) => match computeStep G e₂ x with
      | (n₂, o) => (n₁ + n₂ + 1, o)
  | .star e => match computeStep G e x with
    | (n, .none) => (n + 1, .some [])
    | (n₁, .some x₁) => match computeStep G e (x.removePrefix x₁) with
      | (n₂, .some x₂) => (n₁ + n₂ + 1, x.removePrefix (x₁ ++ x₂))
      | (n₂, .none) => (0, .some []) -- this should not happen
  | .not e => match computeStep G e x with
    | (n, .some _) => (n + 1, .none)
    | (n, .none) => (n + 1, .some [])

variable {x₁ x₂ x y : List Terminal}
variable {n n₁ n₂ : Nat}
variable {o : Option (List Terminal)}
variable {e e₁ e₂ : ParsingExpr}
variable {G : Grammar}



-- theorem step_prefix : @Step G (e, x) (n, .some y) → y <+: x := by
--   intro hStep






end PEG
