import PEG.Extension.Termination

namespace PEG.Extension

def Update.isFixed : Update α → Bool
  | .fixed _ _ => true
  | .reflected _ => false

/-- Syntactic exclusion, including under lookahead and in unused alternatives. -/
def nuFree : Expr → Bool
  | .extra a => a.isFixed
  | .onResult e a => nuFree e && a.isFixed
  | .empty | .term _ | .call _ => true
  | .seq l r _ | .choice l r => nuFree l && nuFree r
  | .neg e | .bind e _ | .capture e | .scope _ e => nuFree e

def NuFreeRules (g : Rules) : Prop := ∀ n, nuFree (g n) = true

private theorem fixed_of_check {test : Nonterminal → Tree α → Bool} {a : Update α}
    (h : a.check test = true) : a.isFixed = true := by
  cases a <;> simp_all [Update.check, Update.isFixed]

theorem nuFree_of_exprOK (h : exprOK s e = true) : nuFree e = true := by
  induction e <;> simp_all [exprOK, writesOK, nuFree, Bool.and_eq_true]
  · exact fixed_of_check h
  · exact fixed_of_check h.2

theorem Models.nuFree (h : Models s g) : NuFreeRules g := fun n => nuFree_of_exprOK (h n).1

private theorem fixed_install (hg : NuFreeRules g) (he : nuFree e = true) :
    NuFreeRules (install g n e) := by
  intro m
  unfold install
  split
  · exact he
  · exact hg m

private theorem fixed_restore (hg : NuFreeRules g) (hh : NuFreeRules h) :
    NuFreeRules (restore ns g h) := by
  intro n
  unfold restore
  split
  · exact hg n
  · exact hh n

private theorem fixed_literal (w : Spelling) : nuFree (literal w) = true := by
  induction w <;> simp_all [literal, nuFree]

private theorem fixed_resolve {f : α → Expr} (hf : ∀ a, nuFree (f a) = true) (u : Tree α Empty) :
    nuFree (resolveWith f u) = true := by
  induction u <;> simp_all [resolveWith, nuFree] <;> contradiction

private theorem fixed_resultLeaf (hg : NuFreeRules g) (w : Spelling) (r : ResultRef) :
    nuFree (resultLeaf g w r) = true := by
  cases r with
  | snapshot n => exact hg n
  | spelling => exact fixed_literal w

private def FixedOutput : Result → Prop
  | .fail => True
  | .hit _ _ g _ => NuFreeRules g

/-- Every derivation in the ν-free fragment transports in either direction and
every returned production remains in that fragment, including copied bodies. -/
private theorem transport (h : StepIn a g e x o) (b : Bool) (hg : NuFreeRules g)
    (he : nuFree e = true) : StepIn b g e x o ∧ FixedOutput o := by
  induction h with
  | empty => exact ⟨.empty, hg⟩
  | termHit => exact ⟨.termHit, hg⟩
  | termMiss h => exact ⟨.termMiss h, trivial⟩
  | termEnd => exact ⟨.termEnd, trivial⟩
  | @call g n _ _ _ ih =>
    obtain ⟨hs, ho⟩ := ih hg (hg n)
    exact ⟨.call hs, ho⟩
  | seqHit _ _ il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨sl, gl⟩ := il hg hl
    obtain ⟨sr, gr⟩ := ir gl hr
    exact ⟨.seqHit sl sr, gr⟩
  | seqMissLeft _ il => exact ⟨.seqMissLeft (il hg (Bool.and_eq_true_iff.mp he).1).1, trivial⟩
  | seqMissRight _ _ il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨sl, gl⟩ := il hg hl
    exact ⟨.seqMissRight sl (ir gl hr).1, trivial⟩
  | choiceHit _ il =>
    obtain ⟨sl, gl⟩ := il hg (Bool.and_eq_true_iff.mp he).1
    exact ⟨.choiceHit sl, gl⟩
  | choiceNext _ _ il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨sr, gr⟩ := ir hg hr
    exact ⟨.choiceNext (il hg hl).1 sr, gr⟩
  | negHit _ ih => exact ⟨.negHit (ih hg he).1, hg⟩
  | negMiss _ ih => exact ⟨.negMiss (ih hg he).1, trivial⟩
  | bindHit _ ih =>
    obtain ⟨hs, gs⟩ := ih hg he
    exact ⟨.bindHit hs, fixed_install gs (fixed_literal _)⟩
  | bindMiss _ ih => exact ⟨.bindMiss (ih hg he).1, trivial⟩
  | write => exact ⟨.write, fixed_install hg (fixed_resolve hg _)⟩
  | captureHit _ ih =>
    obtain ⟨hs, gs⟩ := ih hg he
    exact ⟨.captureHit hs, gs⟩
  | captureMiss _ ih => exact ⟨.captureMiss (ih hg he).1, trivial⟩
  | scopeHit _ ih =>
    obtain ⟨hs, gs⟩ := ih hg he
    exact ⟨.scopeHit hs, fixed_restore hg gs⟩
  | scopeMiss _ ih => exact ⟨.scopeMiss (ih hg he).1, trivial⟩
  | resultWrite _ ih =>
    obtain ⟨hs, gs⟩ := ih hg (Bool.and_eq_true_iff.mp he).1
    exact ⟨.resultWrite hs, fixed_install gs (fixed_resolve (fixed_resultLeaf gs _) _)⟩
  | resultAbsent _ ih => exact ⟨.resultAbsent (ih hg (Bool.and_eq_true_iff.mp he).1).1, trivial⟩
  | resultMiss _ ih => exact ⟨.resultMiss (ih hg (Bool.and_eq_true_iff.mp he).1).1, trivial⟩
  | reflectedWrite | reflectedInvalid => contradiction
  | reflectedResult | reflectedResultInvalid => simp [nuFree, Update.isFixed] at he

/-- Equality of finite outcomes without a rank, nullability or termination hypothesis.
This also equates absence of a finite derivation. -/
theorem conservative (hg : NuFreeRules g) (he : nuFree e = true) :
    Step g e x o ↔ FixedStep g e x o :=
  ⟨fun h => (transport h false hg he).1, fun h => (transport h true hg he).1⟩

end PEG.Extension
