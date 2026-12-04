import PEG.Extension.Termination

namespace PEG.Extension

/-- A cutoff is distinct from a PEG failure. Every completed run carries a
derivation in the unrestricted semantics. Fuel bounds depth, shared by siblings. -/
def parseBounded (store : Store σ) (fuel : Nat) (g : σ) (e : Expr) (x : List Terminal) :
    Option {o : Stored σ // Step (store.view g) e x (o.view store)} := by
  cases fuel with
  | zero => exact none
  | succ depth =>
    cases e with
    | empty => exact some ⟨.hit [] x g none, .empty⟩
    | term c =>
      cases x with
      | nil => exact some ⟨.fail, .termEnd⟩
      | cons d ds =>
        by_cases h : c = d
        · subst d; exact some ⟨.hit [c] ds g none, .termHit⟩
        · exact some ⟨.fail, .termMiss h⟩
    | call n =>
      exact (parseBounded store depth g (store.view g n) x).map fun ⟨o, h⟩ => ⟨o, .call h⟩
    | seq l r k =>
      apply (parseBounded store depth g l x).bind
      rintro ⟨o, hl⟩
      cases o with
      | fail => exact some ⟨.fail, .seqMissLeft hl⟩
      | hit p y g₁ a =>
        apply (parseBounded store depth g₁ r y).map
        rintro ⟨o, hr⟩
        cases o with
        | fail => exact ⟨.fail, .seqMissRight hl hr⟩
        | hit q z g₂ b => exact ⟨.hit (p ++ q) z g₂ (k.select a b), .seqHit hl hr⟩
    | choice l r =>
      apply (parseBounded store depth g l x).bind
      rintro ⟨o, hl⟩
      cases o with
      | fail =>
        exact (parseBounded store depth g r x).map fun ⟨o, hr⟩ => ⟨o, .choiceNext hl hr⟩
      | hit p y g₁ v => exact some ⟨.hit p y g₁ v, .choiceHit hl⟩
    | neg e =>
      apply (parseBounded store depth g e x).map
      rintro ⟨o, h⟩
      cases o with
      | fail => exact ⟨.hit [] x g none, .negHit h⟩
      | hit => exact ⟨.fail, .negMiss h⟩
    | bind e n =>
      apply (parseBounded store depth g e x).map
      rintro ⟨o, h⟩
      cases o with
      | fail => exact ⟨.fail, .bindMiss h⟩
      | hit p y g₁ v =>
        exact ⟨.hit p y (store.put g₁ n (literal p)) v, by
          simpa only [Stored.view, store.view_put] using Step.bindHit (n := n) h⟩
    | capture e =>
      apply (parseBounded store depth g e x).map
      rintro ⟨o, h⟩
      cases o with
      | fail => exact ⟨.fail, .captureMiss h⟩
      | hit p y g₁ v => exact ⟨.hit p y g₁ (some p), .captureHit h⟩
    | scope ns e =>
      apply (parseBounded store depth g e x).map
      rintro ⟨o, h⟩
      cases o with
      | fail => exact ⟨.fail, .scopeMiss h⟩
      | hit p y g₁ v =>
        exact ⟨.hit p y (store.close ns g g₁) v, by
          simpa only [Stored.view, store.view_close] using Step.scopeHit (ns := ns) h⟩
    | extra a =>
      cases a with
      | fixed n u =>
        exact some ⟨.hit [] x (store.put g n (resolve (store.view g) u)) none, by
          simpa only [Stored.view, store.view_put] using Step.write (reflection := true)
            (g := store.view g) (n := n) (u := u) (x := x)⟩
      | reflected op =>
        cases hu : op.resolve? (store.view g) (store.view g) with
        | none => exact some ⟨.fail, .reflectedInvalid rfl hu⟩
        | some pair =>
          obtain ⟨n, u⟩ := pair
          exact some ⟨.hit [] x (store.put g n u) none, by
            simpa only [Stored.view, store.view_put] using Step.reflectedWrite (x := x) rfl hu⟩
    | onResult e a =>
      apply (parseBounded store depth g e x).map
      rintro ⟨o, h⟩
      cases o with
      | fail => exact ⟨.fail, .resultMiss h⟩
      | hit p y g₁ v =>
        cases v with
        | none => exact ⟨.fail, .resultAbsent h⟩
        | some w =>
          cases a with
          | fixed n u =>
            exact ⟨.hit p y (store.put g₁ n (resolveWith (resultLeaf (store.view g₁) w) u)) (some w), by
              simpa only [Stored.view, store.view_put] using Step.resultWrite (n := n) (u := u) h⟩
          | reflected op =>
            cases hu : op.resolve? (store.view g₁) (resultLeaf (store.view g₁) w) with
            | none => exact ⟨.fail, .reflectedResultInvalid rfl h hu⟩
            | some pair =>
              obtain ⟨n, u⟩ := pair
              exact ⟨.hit p y (store.put g₁ n u) (some w), by
                simpa only [Stored.view, store.view_put] using Step.reflectedResult rfl h hu⟩
termination_by fuel

end PEG.Extension
