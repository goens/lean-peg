import PEG.Basic
import PEG.Analysis

namespace PEG

/-- Well-formedness predicate for parsing expressions.
    The key condition is for `star`: the body must not be able to match empty,
    ensuring termination. For `seq`, both sub-expressions must be well-formed;
    the paper's weaker condition (e₁ ⇀ 0 → WF(e₂)) is equivalent in well-formed
    grammars where all sub-expressions are well-formed, but we use the
    unconditional form to enable structural induction in the completeness proof. -/
inductive ParsingExpr.WellFormed [G : Grammar] : ParsingExpr → Prop
  | empty : WellFormed .empty
  | term {a} : WellFormed (.term a)
  | nonterm {A} {e} : (A ← e ∈ G) → WellFormed e → WellFormed (.nonterm A)
  | seq {e₁ e₂} : WellFormed e₁ → WellFormed e₂ → WellFormed (.seq e₁ e₂)
  | choice {e₁ e₂} : WellFormed e₁ → WellFormed e₂ → WellFormed (.choice e₁ e₂)
  | star {e} : WellFormed e → ¬(e ⇀ 0) → WellFormed (.star e)
  | not {e} : WellFormed e → WellFormed (!e)

def Grammar.WellFormed (G : Grammar) : Prop :=
  ∀ e, G.InExpressionSet e → ParsingExpr.WellFormed e

class WellFormedGrammar extends Grammar where
  wellFormed : Grammar.WellFormed G

/-- Helper: if all well-formed expressions handle strictly shorter strings,
    then any well-formed expression handles the given string. -/
theorem wf_expr_handles_aux [G : WellFormedGrammar] {e : ParsingExpr}
    (wf : ParsingExpr.WellFormed e) (x : List Terminal)
    (ih : ∀ (e' : ParsingExpr), ParsingExpr.WellFormed e' →
          ∀ (x' : List Terminal), x'.length < x.length → e'.Handles x') :
    e.Handles x := by
  induction wf generalizing x with
  | empty => exact Or.inl ⟨[], Parses.empty⟩
  | @term a =>
    cases x with
    | nil => exact Or.inr Parses.term_empty_fail
    | cons b tl =>
      by_cases hab : a = b
      · subst hab; exact Or.inl ⟨[a], Parses.term_success⟩
      · exact Or.inr (Parses.term_fail hab)
  | nonterm hRule _ ih_body =>
    rcases ih_body x ih with ⟨y, hp⟩ | hp
    · exact Or.inl ⟨y, Parses.nonterm hRule hp⟩
    · exact Or.inr (Parses.nonterm hRule hp)
  | @seq e₁ e₂ _ _ ih1 ih2 =>
    rcases ih1 x ih with ⟨y, hp1⟩ | hp1
    · -- e₁ matches with y
      obtain ⟨suffix, rfl⟩ := parses_prefix hp1
      cases y with
      | nil =>
        -- e₁ matched empty: e₂ must handle the same string (by inner IH)
        rcases ih2 suffix ih with ⟨z, hp2⟩ | hp2
        · obtain ⟨suffix2, rfl⟩ := parses_prefix hp2
          exact Or.inl ⟨z, @Parses.seq_success _ e₁ e₂ [] z suffix2 hp1 hp2⟩
        · exact Or.inr (@Parses.seq_fail₂ _ e₁ e₂ [] suffix hp1 hp2)
      | cons h t =>
        -- e₁ matched nonempty: suffix is shorter, use outer IH for e��
        have hsuffix : suffix.length < ((h :: t) ++ suffix).length := by
          simp [List.length_append, List.length_cons]; omega
        rcases ih e₂ (by assumption) suffix hsuffix with ⟨z, hp2⟩ | hp2
        · obtain ⟨suffix2, rfl⟩ := parses_prefix hp2
          rw [← List.append_assoc] at hp1 ⊢
          exact Or.inl ⟨(h :: t) ++ z, Parses.seq_success hp1 hp2⟩
        · exact Or.inr (Parses.seq_fail₂ hp1 hp2)
    · -- e₁ fails
      exact Or.inr (Parses.seq_fail₁ hp1)
  | @choice e₁ e₂ _ _ ih1 ih2 =>
    rcases ih1 x ih with ⟨y, hp1⟩ | hp1
    · obtain ⟨suffix, rfl⟩ := parses_prefix hp1
      exact Or.inl ⟨y, Parses.choice₁ hp1⟩
    · rcases ih2 x ih with ⟨y, hp2⟩ | hp2
      · exact Or.inl ⟨y, Parses.choice₂ hp1 hp2⟩
      · exact Or.inr (Parses.choice₂ hp1 hp2)
  | @star e _ hne ih_body =>
    rcases ih_body x ih with ⟨y, hp⟩ | hp
    · -- body matches
      cases y with
      | nil =>
        -- body matched empty: contradicts ¬(e ⇀ 0)
        exact absurd (parses_simulation (Outcome.Simulates0.mpr rfl) hp) hne
      | cons h t =>
        -- body matched nonempty: suffix is shorter
        obtain ⟨suffix, rfl⟩ := parses_prefix hp
        have hsuffix : suffix.length < ((h :: t) ++ suffix).length := by
          simp [List.length_append, List.length_cons]; omega
        have wf_star : ParsingExpr.WellFormed (.star e) := .star (by assumption) hne
        rcases ih (.star e) wf_star suffix hsuffix with ⟨z, hp_star⟩ | hp_star
        · obtain ⟨suffix2, rfl⟩ := parses_prefix hp_star
          rw [← List.append_assoc] at hp ⊢
          exact Or.inl ⟨(h :: t) ++ z, Parses.star_repetition hp hp_star⟩
        · exact absurd hp_star (by intro h; cases h)
    · -- body fails: star succeeds with empty
      exact Or.inl ⟨[], Parses.star_termination hp⟩
  | @not e _ ih_body =>
    rcases ih_body x ih with ⟨y, hp⟩ | hp
    · obtain ⟨suffix, rfl⟩ := parses_prefix hp
      exact Or.inr (Parses.not₁ hp)
    · exact Or.inl ⟨[], Parses.not₂ hp⟩

/-- Any well-formed expression in a well-formed grammar handles all strings. -/
theorem ParsingExpr.WellFormed.handles [G : WellFormedGrammar]
    (wf : ParsingExpr.WellFormed e) (x : List Terminal) : e.Handles x := by
  suffices h : ∀ (n : Nat) (e : ParsingExpr) (wf : ParsingExpr.WellFormed e)
      (x : List Terminal), x.length ≤ n → e.Handles x from
    h x.length e wf x (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro e wf x hlen
    exact wf_expr_handles_aux wf x (fun _ _ x' hlt => absurd hlt (by omega))
  | succ n ih_n =>
    intro e wf x hlen
    exact wf_expr_handles_aux wf x (fun e' wf' x' hlt => ih_n e' wf' x' (by omega))

/-- Well-formed grammars are complete: the start expression handles every input. -/
theorem Grammar.wellformed_complete [G : WellFormedGrammar] : G.Complete := by
  intro x
  have wf_start : ParsingExpr.WellFormed G.start := by
    apply G.wellFormed
    right
    exact Relation.ReflTransGen.refl
  exact wf_start.handles x

/-- The inductive step of completeness (Section 3.5). -/
theorem wellformed_handles [G : WellFormedGrammar] {x} {n} :
  (∀ x' : List Terminal, x'.length ≤ n → G.Handles x') →
  x.length = n + 1 → G.Handles x := by
  intro _ _
  exact Grammar.wellformed_complete x

end PEG
