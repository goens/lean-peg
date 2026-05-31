import PEG.Basic
namespace PEG

inductive Outcome
  | successConsuming : Outcome
  | successEmpty : Outcome
  | failure : Outcome
  deriving DecidableEq, Repr

instance : Zero Outcome where
  zero := Outcome.successEmpty

instance : One Outcome where
  one := Outcome.successConsuming

private abbrev f := Outcome.failure
def Outcome.Success (o : Outcome) : Prop := o ≠ Outcome.failure

@[simp]
theorem Outcome.success0 : Outcome.Success 0 := by
  simp [Outcome.Success]

@[simp]
theorem Outcome.success1 : Outcome.Success 1 := by
  simp [Outcome.Success]

inductive Simulation [G : Grammar] : ParsingExpr → Outcome → Prop
  | empty: Simulation .empty 0
  | term_success {a} : Simulation (.term a) 1
  | term_fail {a} : Simulation (.term a) f
  | nonterm {A} {e} {o} : (A ← e ∈ G) → Simulation e o →
      Simulation (.nonterm A) o
  | seq_empty {e₁ e₂} : Simulation e₁ 0 → Simulation e₂ 0 → Simulation (e₁ ; e₂) 0
  | seq_consuming₁ {e₁ e₂} {s} : s.Success → Simulation e₁ s → Simulation e₂ 1 →
     Simulation (e₁ ; e₂) 1
  | seq_consuming₂ {e₁ e₂} {s} : s.Success → Simulation e₁ 1 → Simulation e₂ s →
     Simulation (e₁ ; e₂) 1
  | seq_failure₁ {e₁ e₂} : Simulation e₁ f → Simulation (e₁ ; e₂) f
  | seq_failure₂ {e₁ e₂} {s} : s.Success → Simulation e₁ s → Simulation e₂ f →
     Simulation (e₁ ; e₂) f
  | choice_success₁ {e₁ e₂} {s} : s.Success → Simulation e₁ s →
     Simulation (e₁ / e₂) s
  | choice₂ {e₁ e₂} {o} : Simulation e₁ f → Simulation e₂ o →
     Simulation (e₁ / e₂) o
  | star_repetition {e} {s} : s.Success → Simulation e s → Simulation (.star e) 1
  | star_termination {e} : Simulation e f → Simulation (.star e) 0
  | not_success {e} : Simulation e f → Simulation (!e) 0
  | not_failure {e} {s} : s.Success → Simulation e s → Simulation (!e) f

def Outcome.Simulates (simulated : Outcome)
  (concrete : Option (List Terminal)) : Prop :=
  match simulated, concrete with
    | Outcome.successConsuming, .some (_::_) => True
    | Outcome.successEmpty, .some [] => True
    | Outcome.failure, .none => True
    | _, _ => False

theorem Outcome.Simulates1 {concrete : Option (List Terminal)} :
  Outcome.Simulates 1 concrete ↔ ∃ x xs, concrete = .some (x :: xs) := by
  constructor
  case mp =>
    intro hsim
    cases concrete
    simp [Outcome.Simulates] at hsim
    case some val => cases val <;> simp_all [Outcome.Simulates]
  case mpr =>
    intro ⟨x, xs, h⟩
    exact cast (congrArg (Simulates 1) (id (Eq.symm h))) trivial

theorem Outcome.Simulates0 {concrete : Option (List Terminal)} :
  Outcome.Simulates 0 concrete ↔ concrete = .some [] := by
  constructor
  case mp =>
    intro hsim
    cases concrete
    simp [Outcome.Simulates] at hsim
    case some val => cases val <;> simp_all [Outcome.Simulates]
  case mpr =>
    intro h
    exact cast (congrArg (Simulates 0) (id (Eq.symm h))) trivial

theorem Outcome.SimulatesF {concrete : Option (List Terminal)} :
  Outcome.Simulates f concrete ↔ concrete = .none := by
  constructor
  case mp =>
    intro hsim
    cases concrete <;> simp_all [Outcome.Simulates]
  case mpr =>
    intro h
    exact cast (congrArg (Simulates f) (id (Eq.symm h))) trivial

theorem Outcome.SimulatesNonempty {simulated : Outcome} {x xs} :
  Outcome.Simulates simulated (.some (x :: xs)) → simulated = 1 := by
  intro hsim
  cases simulated <;> simp [Outcome.Simulates] at hsim; rfl

theorem Outcome.SimulatesEmpty {simulated : Outcome} :
  Outcome.Simulates simulated (.some []) ↔ simulated = 0 := by
  constructor
  case mp =>
    intro hsim
    cases simulated <;> simp [Outcome.Simulates] at hsim; rfl
  case mpr =>
    intro h
    exact (Eq.to_iff (congrFun (congrArg Simulates h) (some []))).mpr trivial

theorem Outcome.SimulatesNone {simulated : Outcome} :
  Outcome.Simulates simulated .none ↔ simulated = f := by
  constructor
  case mp =>
    intro hsim
    cases simulated <;> simp [Outcome.Simulates] at hsim; rfl
  case mpr =>
    intro h
    exact (Eq.to_iff (congrFun (congrArg Simulates h) none)).mpr trivial

theorem parses_simulation [G : Grammar] {e} {x} {simulated} {concrete} :
  simulated.Simulates concrete → Parses (e, x) concrete → Simulation e simulated := by
    intro hout hParses
    generalize hex : (e, x) = ex at hParses
    induction hParses generalizing e x simulated <;> simp only [Prod.mk.injEq] at hex
    case empty =>
      obtain rfl : simulated = 0 := Outcome.SimulatesEmpty.mp hout
      rw [hex.1]
      exact Simulation.empty
    case term_success a xs =>
      obtain rfl : simulated = 1 := Outcome.SimulatesNonempty hout
      rw [hex.1]
      exact Simulation.term_success
    case term_empty_fail =>
      obtain rfl : simulated = f := Outcome.SimulatesNone.mp hout
      rw [hex.1]
      exact Simulation.term_fail
    case term_fail a =>
      obtain rfl : simulated = f := Outcome.SimulatesNone.mp hout
      rw [hex.1]
      exact Simulation.term_fail
    case nonterm A e' x' o hRule hParse ih =>
      rw [hex.1]
      specialize @ih e' x' simulated hout rfl
      exact Simulation.nonterm hRule ih
    case seq_success e₁ e₂ x₁ x₂ y₂ hParse1 hParse2 ih1 ih2 =>
      rw [hex.1]
      cases x₁ <;> cases x₂
      · case nil.nil =>
          obtain rfl : simulated = 0 := Outcome.SimulatesEmpty.mp hout
          apply Simulation.seq_empty
          · exact (ih1 hout ∘ congrArg (Prod.mk e₁)) rfl
          · exact (ih2 hout ∘ congrArg (Prod.mk e₂)) rfl
      · case nil.cons head tail =>
          simp at hout
          obtain rfl : simulated = 1 := Outcome.SimulatesNonempty hout
          apply Simulation.seq_consuming₁ Outcome.success0
          · exact Function.const Grammar (ih1 hout rfl) G
          · exact Function.const Grammar (ih2 hout rfl) G
      · case cons.nil head tail =>
          simp at hout
          obtain rfl : simulated = 1 := Outcome.SimulatesNonempty hout
          apply Simulation.seq_consuming₂ Outcome.success0
          · exact Function.const Grammar (ih1 hout rfl) G
          · exact Function.const Grammar (ih2 hout rfl) G
      · case cons.cons head₁ tail₁ head₂ tail₂ =>
          simp at hout
          obtain rfl : simulated = 1 := Outcome.SimulatesNonempty hout
          apply Simulation.seq_consuming₁ Outcome.success1
          · exact Function.const Grammar (ih1 hout rfl) G
          · exact Function.const Grammar (ih2 hout rfl) G
    case seq_fail₁ e₁ e₂ y hParse1 ih1 =>
      rw [hex.1]
      obtain rfl : simulated = f := Outcome.SimulatesNone.mp hout
      apply Simulation.seq_failure₁
      exact (ih1 hout ∘ congrArg (Prod.mk e₁)) rfl
    case seq_fail₂ e₁ e₂ x' y' hParse1 hParse2 ih1 ih2 =>
      rw [hex.1]
      obtain rfl : simulated = f := Outcome.SimulatesNone.mp hout
      have hSimulatione₁ : ∃ s', (Simulation e₁ s' ∧ s'.Success) := by
        cases x'
        · case nil => exact ⟨0, ⟨ih1 hout rfl, Outcome.success0⟩⟩
        · case cons head tail => exact ⟨1, ⟨ih1 hout rfl, Outcome.success1⟩⟩
      obtain ⟨s', ⟨hsim, hSuccesss'⟩⟩ := hSimulatione₁
      apply Simulation.seq_failure₂ hSuccesss' hsim
      · exact (ih2 hout ∘ congrArg (Prod.mk e₂)) rfl
    case choice₁ e₁ e₂ x' y' hParse1 ih1 =>
      rw [hex.1]
      cases x'
      · obtain rfl : simulated = 0 := Outcome.SimulatesEmpty.mp hout
        exact Simulation.choice_success₁ Outcome.success0 (ih1 hout rfl)
      · obtain rfl : simulated = 1 := Outcome.SimulatesNonempty hout
        exact Simulation.choice_success₁ Outcome.success1 (ih1 hout rfl)
    case choice₂ e₁ e₂ x' o' hParse1 hParse2 ih1 ih2 =>
      rw [hex.1]
      exact Simulation.choice₂ (ih1 (Outcome.SimulatesF.mpr rfl) rfl) (ih2 hout rfl)
    case not₁ e' x' y' hParse ih =>
      rw [hex.1]
      obtain rfl : simulated = f := Outcome.SimulatesNone.mp hout
      cases x'
      · exact Simulation.not_failure Outcome.success0
          (@ih e' ([] ++ y') 0 (Outcome.Simulates0.mpr rfl) rfl)
      · case cons h t =>
          exact Simulation.not_failure Outcome.success1
            (@ih e' ((h :: t) ++ y') 1 (Outcome.Simulates1.mpr ⟨h, t, rfl⟩) rfl)
    case not₂ e' x' hParse ih =>
      rw [hex.1]
      obtain rfl : simulated = 0 := Outcome.SimulatesEmpty.mp hout
      exact Simulation.not_success (ih (Outcome.SimulatesF.mpr rfl) rfl)
    case star_termination e' x' hParse ih =>
      rw [hex.1]
      obtain rfl : simulated = 0 := Outcome.SimulatesEmpty.mp hout
      apply Simulation.star_termination
      exact (ih hout ∘ congrArg (Prod.mk e')) rfl
    case star_repetition e' x₁ x₂ y hParse₁ hParse₂ ih₁ ih₂ =>
      rw [hex.1]
      cases x₁ with
      | nil =>
        simp at hParse₁
        exact absurd hParse₂ (star_loop hParse₁ _)
      | cons h t =>
        obtain rfl : simulated = 1 := Outcome.SimulatesNonempty hout
        exact Simulation.star_repetition Outcome.success1
          (@ih₁ e' ((h :: t) ++ x₂ ++ y) 1 (Outcome.Simulates1.mpr ⟨h, t, rfl⟩) rfl)

infixl:30 " ⇀ " => Simulation

end PEG
