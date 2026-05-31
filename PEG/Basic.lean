import PEG.Util
import PEG.FromMathlib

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
  deriving DecidableEq

infixl:50 " ← " => Rule.mk

class Grammar where
  rules : List Rule
  start : ParsingExpr

def Grammar.get? [G : Grammar] (A : Nonterminal) : Option ParsingExpr :=
  go G.rules where go
  | []           => none
  | Rule.mk A' e :: rs => match A == A' with
    | true  => some e
    | false => go rs

-- TODO: underspecified, what to do in case nt is not in grammar?
def Grammar.getD [G : Grammar] (e : ParsingExpr) (A : Nonterminal) : ParsingExpr :=
  match G.get? A with
    | some e' => e'
    | none => e

instance : Membership Rule Grammar where
  mem G r := G.get? r.nt = .some r.expr

inductive Parses [G : Grammar] :
  ParsingExpr × List Terminal → Option (List Terminal) → Prop
  | empty {x : List Terminal} : Parses (.empty, x) (.some [])
  | term_success {a} {x} : Parses (.term a, a :: x) [a]
  | term_empty_fail {a} : Parses (.term a, []) .none
  | term_fail {a b} {x} : a ≠ b → Parses (.term a, b :: x) .none
  | nonterm {A} {e} {x} {o} : A ← e ∈ G → Parses (e, x) o →
      Parses (.nonterm A, x) o
  | seq_success {e₁ e₂} {x₁ x₂ y} : Parses (e₁, x₁ ++ x₂ ++ y) (.some x₁) →
     Parses (e₂, x₂ ++ y) (.some x₂) →
     Parses (.seq e₁ e₂, x₁ ++ x₂ ++ y) (x₁ ++ x₂)
  | seq_fail₁ {e₁ e₂} {x} : Parses (e₁, x) .none →
     Parses (.seq e₁ e₂, x) .none
  | seq_fail₂ {e₁ e₂} {x y} : Parses (e₁, x ++ y) (.some x) →
     Parses (e₂, y) .none → Parses (.seq e₁ e₂, x ++ y) .none
  | choice₁ {e₁ e₂} {x y} : Parses (e₁, x ++ y) (.some x) →
     Parses (.choice e₁ e₂, x ++ y) x
  | choice₂ {e₁ e₂} {x} {o} : Parses (e₁, x) .none → Parses (e₂, x) o →
     Parses (.choice e₁ e₂, x) o
  | star_repetition {e} {x₁ x₂ y} : Parses (e, x₁ ++ x₂ ++ y) (.some x₁) →
     Parses (.star e, x₂ ++ y) (.some x₂) →
     Parses (.star e, x₁ ++ x₂ ++ y) (.some (x₁ ++ x₂))
  | star_termination {e} {x} : Parses (e, x) .none →
     Parses (.star e, x) (.some [])
  | not₁ {e} {x y} : Parses (e, x ++ y) x → Parses (.not e, x ++ y) .none
  | not₂ {e} {x} : Parses (e, x) .none → Parses (.not e, x) (.some [])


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


def ParsingExpr.Matches [G : Grammar] (e : ParsingExpr) (x : List Terminal) : Prop :=
  ∃ y, @Parses G (e, x) (.some y)

def ParsingExpr.Fails [G : Grammar] (e : ParsingExpr) (x : List Terminal) : Prop :=
  @Parses G (e, x) .none

def ParsingExpr.Handles [G : Grammar] (e : ParsingExpr) (x : List Terminal) : Prop :=
  e.Matches x ∨ e.Fails x

def Grammar.Handles [G : Grammar] (x : List Terminal) : Prop :=
  G.start.Matches x ∨ G.start.Fails x

def Grammar.Complete (G : Grammar) : Prop := ∀ x, G.Handles x

def ParsingExpr.Equiv [G : Grammar] : ParsingExpr → ParsingExpr → Prop :=
  fun e₁ e₂ => ∀ x o, @Parses G (e₁, x) o ↔ @Parses G (e₂, x) o

instance [G : Grammar] : HasEquiv ParsingExpr where
  Equiv := ParsingExpr.Equiv

theorem ParsingExpr.Equiv_refl [G : Grammar] (e : ParsingExpr) :
  ParsingExpr.Equiv e e := by grind [ParsingExpr.Equiv]

theorem ParsingExpr.Equiv_symm [G : Grammar] (e₁ e₂ : ParsingExpr) :
  ParsingExpr.Equiv e₁ e₂ →  ParsingExpr.Equiv e₂ e₁ := by
    grind [ParsingExpr.Equiv]

theorem ParsingExpr.Equiv_trans [G : Grammar] (e₁ e₂ e₃ : ParsingExpr) :
  ParsingExpr.Equiv e₁ e₂ →  ParsingExpr.Equiv e₂ e₃ →
  ParsingExpr.Equiv e₁ e₃ := by grind [ParsingExpr.Equiv]

instance [G : Grammar] : Equivalence ParsingExpr.Equiv where
  refl := ParsingExpr.Equiv_refl
  trans := @ParsingExpr.Equiv_trans G
  symm := @ParsingExpr.Equiv_symm G


variable {x₁ x₂ x y y' : List Terminal}
variable {n n₁ n₂ : Nat}
variable {o o' : Option (List Terminal)}
variable {e e₁ e₂ : ParsingExpr}
variable [G : Grammar]

theorem parses_prefix : Parses (e, x) (.some y) → y <+: x := by
  intro hParses
  generalize hsomey : Option.some y = somey at hParses
  generalize hex : (e, x) = ex at hParses
  induction hParses generalizing e x
  all_goals grind [Parses]

theorem Grammar.rule_unique {e₁ e₂ : ParsingExpr} {A : Nonterminal} :
  A ← e₁ ∈ G → A ← e₂ ∈ G → e₁ = e₂ := by
    simp_all [Membership.mem, Grammar.get?]

theorem parses_nonterm_inv {A : Nonterminal} {x : List Terminal}
 {o : Option (List Terminal)} : Parses (.nonterm A, x) o →
   ∃ e, (A ← e ∈ G) ∧ Parses (e, x) o := by
  intro hParses
  cases hParses with
  | @nonterm _ e' _ _ hRule' hParses' => exists e'

theorem parses_seq_some_inv {e₁ e₂ : ParsingExpr} {z w : List Terminal} :
  Parses (.seq e₁ e₂, z) (.some w) →
  ∃ x₁ x₂ y, z = x₁ ++ x₂ ++ y ∧ w = x₁ ++ x₂ ∧
    Parses (e₁, z) (.some x₁) ∧ Parses (e₂, x₂ ++ y) (.some x₂) := by
  intro h
  cases h with
  | seq_success h1 h2 => exact ⟨_, _, _, rfl, rfl, h1, h2⟩

theorem parses_seq_none_inv {e₁ e₂ : ParsingExpr} {z : List Terminal} :
  Parses (.seq e₁ e₂, z) .none →
  (Parses (e₁, z) .none ∨
   ∃ x y, z = x ++ y ∧ Parses (e₁, z) (.some x) ∧ Parses (e₂, y) .none) := by
  intro h
  cases h with
  | seq_fail₁ h1 => exact Or.inl h1
  | @seq_fail₂ _ _ x₂ y h1 h2  =>
      exact Or.inr ⟨_, _, rfl, h1, h2⟩

theorem parses_seq_inv {e₁ e₂ : ParsingExpr} {z : List Terminal} {o : Option (List Terminal)} :
  Parses (.seq e₁ e₂, z) o →
    (∃ x₁ x₂ y, z = x₁ ++ x₂ ++ y ∧ o = .some (x₁ ++ x₂) ∧ Parses (e₁, z) (.some x₁) ∧ Parses (e₂, x₂ ++ y) (.some x₂)) ∨
    (o = .none ∧ Parses (e₁, z) .none) ∨
    (o = .none ∧ ∃ x y, z = x ++ y ∧ Parses (e₁, z) (.some x) ∧ Parses (e₂, y) .none) := by
    intro hParses
    cases o
    case some w =>
      obtain ⟨x₁, x₂, y, hz, hw, hpx₁, hpx₂⟩ := parses_seq_some_inv hParses
      exact Or.inl ⟨x₁, x₂, y, hz, Option.some_inj.mpr hw, hpx₁, hpx₂⟩
    case none =>
      obtain (hnone₁ | ⟨x, y, hz, hpx₁, hpx₂⟩) := parses_seq_none_inv hParses
      case inl => exact Or.inr (Or.inl ⟨rfl, hnone₁⟩)
      case inr => exact Or.inr (Or.inr ⟨rfl, x, y, hz, hpx₁, hpx₂⟩)

theorem parses_choice_inv {e₁ e₂ : ParsingExpr} {z : List Terminal} {o : Option (List Terminal)} :
  Parses (.choice e₁ e₂, z) o →
  (∃ x y, z = x ++ y ∧ o = .some x ∧ Parses (e₁, z) (.some x)) ∨
  (Parses (e₁, z) .none ∧ Parses (e₂, z) o) := by
  intro h
  cases h with
  | choice₁ h1 => exact Or.inl ⟨_, _, rfl, rfl, h1⟩
  | @choice₂ _ _ x o h1 h2 => exact Or.inr ⟨h1, h2⟩

theorem parses_star_inv {e : ParsingExpr} {z : List Terminal} {o : Option (List Terminal)} :
  Parses (.star e, z) o →
  (∃ x y w, z = x ++ y ++ w ∧ o = .some (x ++ y) ∧
    Parses (e, z) (.some x) ∧ Parses (.star e, y ++ w) (.some y)) ∨
  (Parses (e, z) .none ∧ o = .some []) := by
  intro h
  cases h with
  | star_repetition h1 h2 => exact Or.inl ⟨_, _, _, rfl, rfl, h1, h2⟩
  | @star_termination _ _ h1 => exact Or.inr ⟨h1, rfl⟩

theorem parses_not_inv {e : ParsingExpr} {z : List Terminal} {o : Option (List Terminal)} :
  Parses (.not e, z) o →
  (∃ x, Parses (e, z) (.some x) ∧ o = .none) ∨
  (Parses (e, z) .none ∧ o = .some []) := by
  intro h
  cases h with
  | not₁ h1 => exact Or.inl ⟨_, h1, rfl⟩
  | @not₂ _ _ h1 => exact Or.inr ⟨h1, rfl⟩

theorem parses_unique : Parses (e, x) o → Parses (e, x) o' →
  o = o' := by
  intro hy hy'
  generalize hex : (e, x) = ex at hy hy'
  induction hy generalizing e x o'
  case empty => grind [Parses]
  case term_success => grind [Parses]
  case term_empty_fail => grind [Parses]
  case term_fail => grind [Parses]
  case nonterm A e' x' o hRule hParses ih =>
    cases hy'
    case nonterm e'' hR'' hstep'' =>
    have he'e'' : e' = e'' := by apply Grammar.rule_unique hRule hR''
    subst he'e''
    exact ih rfl hstep''
  case seq_success e₁ e₂ x₁ x₂ y'' hparse1 hparse2 ih1 ih2 =>
    simp only [Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    rcases parses_seq_inv hy' with ⟨x₁', x₂', y''', hz, hw, hpx₁', hpx₂'⟩ |
                                    ⟨-, hpx₁'⟩ |
                                    ⟨-, x', y', hzy, hpx₁'', hpx₂''⟩
    · obtain rfl : x₁ = x₁' := Option.some.inj (ih1 rfl hpx₁')
      simp only [List.append_assoc] at hz
      have hrest : x₂ ++ y'' = x₂' ++ y''' := List.append_cancel_left hz
      rw [← hrest] at hpx₂'
      obtain rfl : x₂ = x₂' := Option.some.inj (ih2 rfl hpx₂')
      simp_all
    · exact absurd (ih1 rfl hpx₁') (by simp)
    · obtain rfl : x₁ = x' := Option.some.inj (ih1 rfl hpx₁'')
      simp only [List.append_assoc] at hzy
      have hrest : x₂ ++ y'' = y' := List.append_cancel_left hzy
      rw [← hrest] at hpx₂''
      exact absurd (ih2 rfl hpx₂'') (by simp)
  case seq_fail₁ e₁ e₂ x hparse1 ih1 =>
    simp only [Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    rcases parses_seq_inv hy' with ⟨x₁', x₂', y''', hz, hw, hpx₁', hpx₂'⟩ |
                                    ⟨ho', hpx₁'⟩ |
                                    ⟨-, x', y', hzy, hpx₁'', hpx₂''⟩
    · exact absurd (ih1 rfl hpx₁') (by simp)
    · exact ho'.symm
    · exact absurd (ih1 rfl hpx₁'') (by simp)
  case seq_fail₂ e₁ e₂ x y hparse1 hparse2 ih1 ih2 =>
    simp only [Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    rcases parses_seq_inv hy' with ⟨x₁', x₂', y''', hz, hw, hpx₁', hpx₂'⟩ |
                                    ⟨ho', hpx₁'⟩ |
                                    ⟨ho', x', y', hzy, hpx₁'', hpx₂''⟩
    · obtain rfl : x = x₁' := Option.some.inj (ih1 rfl hpx₁')
      simp only [List.append_assoc] at hz
      have hrest : y = x₂' ++ y''' := List.append_cancel_left hz
      rw [← hrest] at hpx₂'
      exact absurd (ih2 rfl hpx₂') (by simp)
    · exact absurd (ih1 rfl hpx₁') (by simp)
    · obtain rfl : x = x' := Option.some.inj (ih1 rfl hpx₁'')
      have hrest : y = y' := List.append_cancel_left hzy
      rw [← hrest] at hpx₂''
      exact ho'.symm
  case choice₁ e₁ e₂ x y hparse1 ih1 =>
    simp only [Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    rcases parses_choice_inv hy' with ⟨x', y', hxy, ho', hpx₁'⟩ | ⟨hfail, hpx₂'⟩
    · obtain rfl : x = x' := Option.some.inj (ih1 rfl hpx₁')
      exact ho'.symm
    · exact absurd (ih1 rfl hfail) (by simp)
  case choice₂ e₁ e₂ x o hfail1 hparse2 ih1 ih2 =>
    simp only [Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    rcases parses_choice_inv hy' with ⟨x', y', hxy, ho', hpx₁'⟩ | ⟨hfail', hpx₂'⟩
    · exact absurd (ih1 rfl hpx₁') (by simp)
    · exact ih2 rfl hpx₂'
  case star_repetition e x₁ x₂ y hparse1 hparse2 ih1 ih2 =>
    simp only [Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    rcases parses_star_inv hy' with ⟨x₁', x₂', y''', hz, hw, hpx₁', hpx₂'⟩ | ⟨hfail, ho'⟩
    · obtain rfl : x₁ = x₁' := Option.some.inj (ih1 rfl hpx₁')
      simp only [List.append_assoc] at hz
      have hrest : x₂ ++ y = x₂' ++ y''' := List.append_cancel_left hz
      rw [← hrest] at hpx₂'
      obtain rfl : x₂ = x₂' := Option.some.inj (ih2 rfl hpx₂')
      simp_all
    · exact absurd (ih1 rfl hfail) (by simp)
  case star_termination e x hfail ih =>
    simp only [Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    rcases parses_star_inv hy' with ⟨x₁', x₂', y''', hz, hw, hpx₁', hpx₂'⟩ | ⟨hfail', ho'⟩
    · exact absurd (ih rfl hpx₁') (by simp)
    · exact ho'.symm
  case not₁ e x y hparse ih =>
    simp only [Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    rcases parses_not_inv hy' with ⟨x', hpx', ho'⟩ | ⟨hfail, ho'⟩
    · exact ho'.symm
    · exact absurd (ih rfl hfail) (by simp)
  case not₂ e x hfail ih =>
    simp only [Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    rcases parses_not_inv hy' with ⟨x', hpx', ho'⟩ | ⟨hfail', ho'⟩
    · exact absurd (ih rfl hpx') (by simp)
    · exact ho'.symm

theorem star_loop : Parses (e, x) (.some []) → ∀ o, ¬ ((.star e, x) ⟹ o) := by
  intro heps o hcontra
  generalize hex : (e.star, x) = ex at heps hcontra
  induction hcontra
  any_goals grind [Parses]
  case star_repetition e' x₁ x₂ y h₁ h₂ ih1 ih2 =>
    simp only [Prod.mk.injEq, ParsingExpr.star.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    have hx1 : x₁ = [] := Option.some.inj (parses_unique h₁ heps)
    subst hx1
    exact ih2 rfl
  case star_termination =>
    simp only [Prod.mk.injEq, ParsingExpr.star.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    exact absurd (parses_unique heps ‹_ ⟹ none›) (by simp)

partial def computeParses (G : Grammar) (e : ParsingExpr) (x : List Terminal) :
  Option (List Terminal) := match e with
  | .empty => (.some [])
  | .term a => match x with
    | [] => (.none)
    | b::_ => if a = b then
      (.some [a]) else (.none)
  | .nonterm A => computeParses G (G.getD .empty A) x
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

section ExpressionSet

def ParsingExpr.IsSubexpressionImmediate : ParsingExpr → ParsingExpr → Prop
  | e, .seq e₁ e₂ => e = e₁ ∨ e = e₂
  | e, .choice e₁ e₂ => e = e₁ ∨ e = e₂
  | e, .star e' => e = e'
  | e, .not e' => e = e'
  | _, _ => False

private def ParsingExpr.decideIsSubexpressionImmediate (e₁ e₂ : ParsingExpr) :
  Decidable (e₁.IsSubexpressionImmediate e₂) := match e₂ with
     | .empty => isFalse (by simp_all [ParsingExpr.IsSubexpressionImmediate])
     | .term a => isFalse (by simp [ParsingExpr.IsSubexpressionImmediate])
     | .nonterm A => isFalse (by simp [ParsingExpr.IsSubexpressionImmediate])
     | .seq e₁' e₂' =>
       if h₁ : e₁ = e₁'
       then isTrue (Or.inl h₁)
       else if h₂ : e₁ = e₂'
         then isTrue (Or.inr h₂)
         else isFalse (by simp [ParsingExpr.IsSubexpressionImmediate]; grind)
      | .choice e₁' e₂' =>
       if h₁ : e₁ = e₁'
       then isTrue (Or.inl h₁)
       else if h₂ : e₁ = e₂'
         then isTrue (Or.inr h₂)
         else isFalse (by simp [ParsingExpr.IsSubexpressionImmediate]; grind)
      | .star e' =>
        if h : e₁ = e'
        then isTrue h
        else isFalse (by simp [ParsingExpr.IsSubexpressionImmediate]; grind)
      | .not e' =>
        if h : e₁ = e'
        then isTrue h
        else isFalse (by simp [ParsingExpr.IsSubexpressionImmediate]; grind)


instance : DecidableRel ParsingExpr.IsSubexpressionImmediate :=
  ParsingExpr.decideIsSubexpressionImmediate

def ParsingExpr.IsSubexpression : ParsingExpr → ParsingExpr → Prop :=
  Relation.ReflTransGen ParsingExpr.IsSubexpressionImmediate

def ParsingExpr.decideIsSubexpression (e₁ e₂ : ParsingExpr) :
    Decidable (e₁.IsSubexpression e₂) :=
  if hne : e₁ = e₂ then
    isTrue (hne ▸ Relation.ReflTransGen.refl)
  else match e₂ with
    | .empty => isFalse (by
        intro h; cases h with
        | refl => exact hne rfl
        | tail _ step => exact step)
    | .term _ => isFalse (by
        intro h; cases h with
        | refl => exact hne rfl
        | tail _ step => exact step)
    | .nonterm _ => isFalse (by
        intro h; cases h with
        | refl => exact hne rfl
        | tail _ step => exact step)
    | .seq e₁' e₂' =>
      match e₁.decideIsSubexpression e₁' with
      | isTrue h₁ => isTrue (h₁.tail (Or.inl rfl))
      | isFalse h₁ => match e₁.decideIsSubexpression e₂' with
        | isTrue h₂ => isTrue (h₂.tail (Or.inr rfl))
        | isFalse h₂ => isFalse (by
            intro h; cases h with
            | refl => exact hne rfl
            | tail h' step =>
              simp [IsSubexpressionImmediate] at step
              rcases step with rfl | rfl
              · exact h₁ h'
              · exact h₂ h')
    | .choice e₁' e₂' =>
      match e₁.decideIsSubexpression e₁' with
      | isTrue h₁ => isTrue (h₁.tail (Or.inl rfl))
      | isFalse h₁ => match e₁.decideIsSubexpression e₂' with
        | isTrue h₂ => isTrue (h₂.tail (Or.inr rfl))
        | isFalse h₂ => isFalse (by
            intro h; cases h with
            | refl => exact hne rfl
            | tail h' step =>
              simp [IsSubexpressionImmediate] at step
              rcases step with rfl | rfl
              · exact h₁ h'
              · exact h₂ h')
    | .star e' =>
      match e₁.decideIsSubexpression e' with
      | isTrue h₁ => isTrue (h₁.tail rfl)
      | isFalse h₁ => isFalse (by
          intro h; cases h with
          | refl => exact hne rfl
          | tail h' step =>
            simp [IsSubexpressionImmediate] at step
            exact h₁ (step ▸ h'))
    | .not e' =>
      match e₁.decideIsSubexpression e' with
      | isTrue h₁ => isTrue (h₁.tail rfl)
      | isFalse h₁ => isFalse (by
          intro h; cases h with
          | refl => exact hne rfl
          | tail h' step =>
            simp [IsSubexpressionImmediate] at step
            exact h₁ (step ▸ h'))

instance : DecidableRel ParsingExpr.IsSubexpression :=
  ParsingExpr.decideIsSubexpression

def Grammar.InExpressionSet (G : Grammar) (e : ParsingExpr) : Prop :=
  (∃ A e', A ← e' ∈ G ∧ e.IsSubexpression e') ∨ e.IsSubexpression G.start

end ExpressionSet

end PEG
