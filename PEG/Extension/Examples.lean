import PEG.Extension.Bounded

namespace PEG.Extension.Examples

/-! A grammar accepted by the paper's local WF premises, with a single
fixed update target and a snapshot as the entire update template. -/
private def body : Expr := .seq (Expr.write `A (Template.snapshot `B)) (.call `A)

private def original (n : Nonterminal) : Expr :=
  if n = `A then .term 'a' else if n = `B then .call `A else if n = `S then body else .empty

/-- Sufficient introduction rules from the paper on the witness fragment. Requiring both sides of a sequence proves its conditional
premise for any Hook relation. A snapshot checks its source in the old grammar. -/
private inductive LocalWF (g : Rules) : Expr → Prop where
  | empty : LocalWF g .empty
  | term : LocalWF g (.term c)
  | call : LocalWF g (g n) → LocalWF g (.call n)
  | seq : LocalWF g l → LocalWF g r → LocalWF g (.seq l r)
  | writeCall : LocalWF g (.call src) → LocalWF g (Expr.write n (.call src))
  | writeSnapshot : LocalWF g (.call src) → LocalWF g (Expr.write n (Template.snapshot src))

private theorem local_wf : ∀ n, LocalWF original (original n) := by
  have ha : LocalWF original (.call `A) := .call .term
  have hb : LocalWF original (.call `B) := .call ha
  intro n
  unfold original
  split
  · exact .term
  split
  · exact ha
  split
  · exact .seq (.writeSnapshot hb) ha
  · exact .empty

private theorem no_self_call (loop : g n = .call n) (h : Step g (.call n) x o) : False := by
  generalize he : Tree.call n = e at h
  induction h <;> grind

private theorem loops_after_write (hloop : resolve g u = .call n) (x : List Terminal)
    (o : Result) : ¬ Step g (.seq (Expr.write n u) (.call n)) x o := by
  intro h
  cases h with
  | seqHit first second | seqMissRight first second =>
    cases first
    exact no_self_call (g := install g n (resolve g u)) (by simpa [install] using hloop) second
  | seqMissLeft first => cases first

/-- No finite success or failure derivation exists, for any input. -/
theorem snapshot_diverges (x : List Terminal) (o : Result) : ¬ Step original (.call `S) x o := by
  intro h
  cases h with
  | call h => exact loops_after_write (g := original) (u := Template.snapshot `B) (n := `A) rfl x o h

/-- The same failure even in the sublanguage without snapshots. -/
theorem live_call_diverges (g : Rules) (n : Nonterminal) (x : List Terminal) (o : Result) :
    ¬ Step g (.seq (Expr.write n (.call n)) (.call n)) x o :=
  loops_after_write rfl x o

example : LocalWF original (.seq (Expr.write `A (.call `A)) (.call `A)) :=
  .seq (.writeCall (.call .term)) (.call .term)

/-- No signature can certify this update together with the two initial bodies. -/
theorem snapshot_rejected (s : Signature) (hg : Models s original) : False := by
  have hb := (hg `B).2.1
  change (s `A).rank + 1 ≤ (s `B).rank at hb
  have hw := (Bool.and_eq_true_iff.mp (hg `S).1).1
  change templateOK s `A (Template.snapshot `B) = true at hw
  have hs := (of_decide_eq_true (Bool.and_eq_true_iff.mp hw).2).1
  change (s `B).rank ≤ (s `A).rank at hs
  omega

/-! A small typedef-style extension. Capture a spelling, add it to the old
type-name alternatives, then recognize it using the newly installed production. -/
private def addSpelling : Expr :=
  .write `TypeName (.choice (Template.snapshot `Spelling) (Template.snapshot `TypeName))

private def typedefBody : Expr :=
  .seq (.bind (.term 't') `Spelling) (.seq addSpelling (.call `TypeName))

private def typedefRules : List Production := [
  ⟨`TypeName, .term 'i', ⟨0, false⟩⟩,
  ⟨`Spelling, .term 's', ⟨0, false⟩⟩,
  ⟨`Decl, typedefBody, ⟨0, false⟩⟩]

example : Production.check typedefRules = true := by decide

example (x : List Terminal) : ∃ o, Step (Production.rules typedefRules) (.call `Decl) x o :=
  Production.check_terminates (by decide) _ _

example : ∃ g, Step (Production.rules typedefRules) (.call `Decl) ['t', 't']
    (.hit ['t', 't'] [] g) ∧ g `TypeName = .choice (literal ['t']) (.term 'i') := by
  let captured := install (Production.rules typedefRules) `Spelling (literal ['t'])
  let updated := install captured `TypeName (.choice (literal ['t']) (.term 'i'))
  refine ⟨updated, .call ?_, rfl⟩
  change Step (Production.rules typedefRules) typedefBody _ _
  have capture : Step (Production.rules typedefRules) (.bind (.term 't') `Spelling)
      ['t', 't'] (.hit ['t'] ['t'] captured) := .bindHit .termHit
  have write : Step captured addSpelling ['t'] (.hit [] ['t'] updated) := .write
  have useName : Step updated (.call `TypeName) ['t'] (.hit ['t'] [] updated) :=
    .call (.choiceHit (.seqHit .termHit .empty))
  exact .seqHit capture (.seqHit write useName)

/-- A speculative write followed by a terminal that can fail. -/
private def speculative : Expr := .seq (Expr.write `TypeName (.term 'x')) (.term 'z')

example (g : Rules) (ha : g `TypeName = .term 'a') :
    Step g (.choice speculative (.seq (.neg speculative) (.call `TypeName))) ['a'] (.hit ['a'] [] g) := by
  have miss : Step g speculative ['a'] .fail := .seqMissRight .write (.termMiss (by decide : 'z' ≠ 'a'))
  exact .choiceNext miss (.seqHit (.negHit miss) (.call (ha ▸ Step.termHit)))

/-- Lookahead over a successful write fails and discards the new state. -/
example (g : Rules) (ha : g `TypeName = .term 'a') :
    Step g (.choice (.neg (Expr.write `TypeName (.term 'x'))) (.call `TypeName))
      ['a'] (.hit ['a'] [] g) :=
  .choiceNext (.negMiss .write) (.call (ha ▸ Step.termHit))

/-- Guarded live recursion remains admissible even at rank zero. -/
example : Production.check [⟨`R, .choice (.seq (.term 'x') (.call `R)) .empty, ⟨0, true⟩⟩] = true := by
  decide

/-- A scoped update may export a snapshot of a local change. The scope restores
the selected production and preserves both the exported rule and the returned name. -/
example (g : Rules) (tail : List Terminal) :
    let producer : Expr := .seq (Expr.write `Local (.term 'n')) (.capture (.term 'q')) .right
    let template : ResultTemplate := .choice (.extra .spelling) (.extra (.snapshot `Local))
    ∃ h, Step g (.scope [`Local] (Expr.writeResult producer `Exported template)) ('q' :: tail)
      (.hit ['q'] tail h (some ['q'])) ∧ h `Local = g `Local ∧
        h `Exported = .choice (literal ['q']) (.term 'n') := by
  let inner := install g `Local (.term 'n')
  let exported := install inner `Exported (.choice (literal ['q']) (.term 'n'))
  refine ⟨restore [`Local] g exported, ?_, rfl, rfl⟩
  have produced : Step g (.seq (Expr.write `Local (.term 'n')) (.capture (.term 'q')) .right)
      ('q' :: tail) (.hit ['q'] tail inner (some ['q'])) := .seqHit .write (.captureHit .termHit)
  exact .scopeHit (.resultWrite (n := `Exported)
    (u := .choice (.extra .spelling) (.extra (.snapshot `Local))) produced)

/-- An empty spelling is a value and can be installed as a literal. -/
example (g : Rules) (x : List Terminal) :
    Step g (.writeResult (.capture .empty) `A (.extra .spelling)) x
      (.hit [] x (install g `A .empty) (some [])) :=
  .resultWrite (.captureHit .empty)

/-- A successful producer that returns no spelling makes the update fail.
A retried alternative sees the grammar from before that producer ran. -/
example (g : Rules) (ha : g `A = .term 'a') :
    let missing := Expr.writeResult (Expr.write `A (.term 'x')) `B (.extra .spelling)
    Step g (.choice missing (.call `A)) ['a'] (.hit ['a'] [] g) :=
  .choiceNext (.resultAbsent .write) (.call (ha ▸ Step.termHit))

/-- Even a temporary change must respect its target's bound. The installed
empty spelling could be used by a live call before the scope exits. -/
example : Production.check [
    ⟨`A, .term 'a', ⟨0, false⟩⟩,
    ⟨`S, .scope [`A] (.seq (Expr.writeResult (.capture .empty) `A (.extra .spelling)) (.call `A)),
      ⟨1, true⟩⟩] = false := by decide

/-! Reflection reads both the target and the template in the grammar at the
write. Changing the slot later cannot retarget the call already installed. -/
private def byName : Expr := .update (.nu `slot) (.extra (.nu `slot))
private def named : Rules := install (fun _ => .empty) `slot (literal ['A'])

/-- Starting with the input spelling A in the slot, μ(ν(slot) ↦ ν(slot))
installs A ← A. The next call has no finite derivation, on any input. -/
theorem reflected_self_call_diverges (x : List Terminal) (o : Result) :
    ¬ Step named (.seq byName (.call `A)) x o := by
  intro h
  cases h with
  | seqHit first second | seqMissRight first second =>
    cases first with
    | reflectedWrite _ hr =>
      change some (`A, (Tree.call `A : Expr)) = _ at hr
      cases hr
      exact no_self_call (by simp [install]) second
  | seqMissLeft first =>
    cases first with
    | reflectedInvalid _ hr => contradiction

private def complete (g : Production.Table) (e : Expr) (x : String) : Option Bool :=
  (parseBounded Production.tableStore 100 g e x.toList).map fun r =>
    match r.val with
    | .hit _ rest _ _ => rest.isEmpty
    | .fail => false

private def names : Production.Table := .ofList [
  (`slot, literal ['A']), (`A, .term 'a'), (`B, .term 'b'), (`bad, .choice .empty .empty)]
private def aliasA := Expr.update (.fixed `Alias) (.extra (.nu `slot))
private def putX := Expr.update (.nu `slot) (.term 'x')

-- Scope restores the decoded target A while preserving the alias installed inside.
#guard complete names (.seq (.scope [`A] (.seq aliasA (.seq putX (.call `Alias)))) (.call `Alias)) "xa" == some true
-- Rebinding the slot to B leaves the installed call to A intact.
#guard complete names (.seq aliasA (.seq (.bind (.term 'B') `slot) (.call `Alias))) "Ba" == some true

private def postTarget : Expr :=
  Expr.updateResult (.capture (.bind (.term 'B') `slot)) (.nu `slot)
    (.choice (.extra (.plain .spelling)) (.extra (.nu `slot)))
-- The producer changes both the target and the name spliced into the template.
example : ∃ after, Step named postTarget ['B'] (.hit ['B'] [] after (some ['B'])) ∧
    after `B = .choice (literal ['B']) (.call `B) :=
  ⟨_, .reflectedResult rfl (.captureHit (.bindHit .termHit)) rfl, rfl⟩

#guard complete names (.seq postTarget (.call `B)) "BB" == some true

private def invalidResult := Expr.updateResult (.capture putX) (.fixed `Alias)
  (.choice (.term 'z') (.extra (.nu `bad)))
-- A malformed reference invalidates the entire template, including in an
-- unchosen alternative. The fallback sees A's production from before the producer.
#guard complete names (.choice invalidResult (.call `A)) "a" == some true
#guard complete names (.update (.nu `bad) .empty) "" == some false
#guard complete names (.update (.nu `unset) .empty) "" == some false
#guard complete names (.updateResult .empty (.nu `slot) .empty) "" == some false
#guard complete names (.choice (.seq putX (.neg .empty)) (.call `A)) "a" == some true

example (s : Signature) : exprOK s (.choice .empty aliasA) = false := rfl
example (s : Signature) : exprOK s postTarget = false := rfl
example (s : Signature) : exprOK s byName = false := rfl

end PEG.Extension.Examples
