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

inductive Parses {G : Grammar} :
  ParsingExpr × List Terminal → Option (List Terminal) → Prop
  | empty {x : List Terminal} : Parses (.empty, x) (.some [])
  | term_success {a} {x} : Parses (.term a, a :: x) [a]
  | term_fail {a b} {x} : a ≠ b → Parses (.term a, []) .none →
      Parses (.term a, b :: x) .none
  | nonterm {A} {e} {x} {o} : A ← e ∈ G.rules → Parses (e, x) o →
      Parses (.nonterm A, x) o
  | seq_success {e₁ e₂} {x₁ x₂ y} : Parses (e₁, x₁ ++ x₂ ++ y) (.some x₁) →
     Parses (e₂, x₂ ++ y) (.some x₂) →
     Parses (.seq e₁ e₂, x₁ ++ x₂ ++ y) (x₁ ++ x₂)
  | seq_fail₁ {e₁ e₂} {x} : Parses (e₁, x) .none →
     Parses (.seq e₁ e₂, x) .none
  | seq_fail₂ {e₁ e₂} {x y} : Parses (e₁, x ++ y) (.some x) →
     Parses (e₂, y) .none →
     Parses (.seq e₁ e₂, x ++ y) .none
  | choice₁ {e₁ e₂} {x y} : Parses (e₁, x ++ y) (.some x) →
     Parses (.choice e₁ e₂, x ++ y) x
  | choice₂ {e₁ e₂} {x y} {o} : Parses (e₁, x ++ y) .none →
     Parses (e₂, x) o →
     Parses (.choice e₁ e₂, x) o
  | star_repetition {e} {x₁ x₂ y} : Parses (e, x₁ ++ x₂ ++ y) (.some x₁) →
     Parses (.star e, x₂ ++ y) (.some x₂) →
     Parses (.star e, x₁ ++ x₂ ++ y) (.some (x₁ ++ x₂))
  | star_termination {e} {x} : Parses (e, x) .none →
     Parses (.star e, x) (.some [])
  | not₁ {e} {x y} : Parses (e, x ++ y) x →
     Parses (.not e, x ++ y) .none
  | not₂ {e} {x} : Parses (e, x) .none →
     Parses (.not e, x) (.some [])


notation "ε" => ParsingExpr.empty
infixl:20 " ⟹ " => Parses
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

def ParsingExpr.Matches (G : Grammar) (e : ParsingExpr) (x : List Terminal) : Prop :=
  ∃ y, @Parses G (e, x) (.some y)

def ParsingExpr.Fails (G : Grammar) (e : ParsingExpr) (x : List Terminal) : Prop :=
  @Parses G (e, x) .none

def ParsingExpr.Handles (G : Grammar) (e : ParsingExpr) (x : List Terminal) : Prop :=
  e.Matches G x ∨ e.Fails G x

def Grammar.Handles (G : Grammar) (x : List Terminal) : Prop :=
  G.start.Matches G x ∨ G.start.Fails G x

def Grammar.Complete (G : Grammar) : Prop := ∀ x, G.Handles x

def ParsingExpr.Equiv {G : Grammar} : ParsingExpr → ParsingExpr → Prop :=
  fun e₁ e₂ => ∀ x o, @Parses G (e₁, x) o ↔ @Parses G (e₂, x) o

instance {G : Grammar} : HasEquiv ParsingExpr where
  Equiv := @ParsingExpr.Equiv G

theorem ParsingExpr.Equiv_refl {G : Grammar} (e : ParsingExpr) :
  @ParsingExpr.Equiv G e e := by grind [ParsingExpr.Equiv]

theorem ParsingExpr.Equiv_symm {G : Grammar} (e₁ e₂ : ParsingExpr) :
  @ParsingExpr.Equiv G e₁ e₂ →  @ParsingExpr.Equiv G e₂ e₁ := by
    grind [ParsingExpr.Equiv]

theorem ParsingExpr.Equiv_trans {G : Grammar} (e₁ e₂ e₃ : ParsingExpr) :
  @ParsingExpr.Equiv G e₁ e₂ →  @ParsingExpr.Equiv G e₂ e₃ →
  @ParsingExpr.Equiv G e₁ e₃ := by grind [ParsingExpr.Equiv]

instance {G : Grammar} : Equivalence (@ParsingExpr.Equiv G) where
  refl := ParsingExpr.Equiv_refl
  trans := @ParsingExpr.Equiv_trans G
  symm := @ParsingExpr.Equiv_symm G


variable {x₁ x₂ x y : List Terminal}
variable {n n₁ n₂ : Nat}
variable {o : Option (List Terminal)}
variable {e e₁ e₂ : ParsingExpr}
variable {G : Grammar}

theorem step_prefix : @Parses G (e, x) (.some y) → y <+: x := by
  intro hParses
  induction hParses


partial def computeParses (G : Grammar) (e : ParsingExpr) (x : List Terminal) :
  Option (List Terminal) := match e with
  | .empty => (.some [])
  | .term a => match x with
    | [] => (.none)
    | b::_ => if a = b then
      (.some [a]) else (.none)
  | .nonterm A => computeParses G (G.get A) x
  | .seq e₁ e₂ => match computeParses G e₁ x with
    | .none => .none
    | .some x₁ => match computeParses G e₂ (x.removePrefix x₁) with
      | .none => .none
      | .some x₂ =>  .some (x₁ ++ x₂)
  | .choice e₁ e₂ => match computeParses G e₁ x with
    | .some x₁ => .some x₁
    | .none => computeParses G e₂ x
  | .star e => match computeParses G e x with
    | .none =>  .some []
    | .some x₁ => match computeParses G e (x.removePrefix x₁) with
      | .some x₂ => x.removePrefix (x₁ ++ x₂)
      | .none => .some [] -- this should not happen
  | .not e => match computeParses G e x with
    | .some _ => .none
    | .none => .some []


end PEG
