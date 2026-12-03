import PEG.Extension.Core

namespace PEG.Extension

/-- A production may call names of strictly lower rank before consuming.
`nullable` permits success with an empty match. Both fields are upper bounds. -/
structure Profile where
  rank : Nat
  nullable : Bool
  deriving DecidableEq, Repr

abbrev Signature := Nonterminal → Profile

namespace Profile
variable {a b c d : Profile}

def Fits (p limit : Profile) : Prop :=
  p.rank ≤ limit.rank ∧ (p.nullable = true → limit.nullable = true)

instance (p limit : Profile) : Decidable (p.Fits limit) := by unfold Fits; infer_instance

theorem Fits.refl (p : Profile) : p.Fits p := ⟨Nat.le_refl _, id⟩

theorem Fits.trans (ab : a.Fits b) (bc : b.Fits c) : a.Fits c :=
  ⟨Nat.le_trans ab.1 bc.1, bc.2 ∘ ab.2⟩

def seq (l r : Profile) : Profile :=
  ⟨if l.nullable then max l.rank r.rank else l.rank, l.nullable && r.nullable⟩

def choice (l r : Profile) : Profile :=
  ⟨max l.rank r.rank, l.nullable || r.nullable⟩

theorem seq_mono (hl : a.Fits b) (hr : c.Fits d) : (a.seq c).Fits (b.seq d) := by
  obtain ⟨ar, an⟩ := a
  obtain ⟨br, bn⟩ := b
  cases an <;> cases bn <;> simp_all [Fits, seq, Nat.max_le] <;> omega

theorem choice_mono (hl : a.Fits b) (hr : c.Fits d) : (a.choice c).Fits (b.choice d) := by
  constructor
  · have := hl.1
    have := hr.1
    simp only [choice]
    omega
  · simp only [choice, Bool.or_eq_true]
    exact Or.imp hl.2 hr.2

end Profile

/-- Conservative failure information for lookahead. In particular !ε always
fails, which matters when it is the seed of an extensible production. -/
def mayFail : Tree α → Bool
  | .empty => false
  | .seq l r => mayFail l || mayFail r
  | .choice l r => mayFail l && mayFail r
  | .bind e _ => mayFail e
  | _ => true

private theorem resolve_mayFail (g : Rules) (u : Template) :
    mayFail (resolve g u) = true → mayFail u = true := by
  induction u <;> simp_all [resolve, mayFail] <;> grind

private theorem step_mayFail (h : Step g e x .fail) : mayFail e = true := by
  generalize heq : Result.fail = o at h
  induction h <;> cases heq <;> simp_all [mayFail]

/-- Grade a tree using the designated meaning of its extra leaves. A snapshot
inherits the source body's bound. A live call charges one additional rank. -/
def profile (s : Signature) (leaf : α → Profile) : Tree α → Profile
  | .empty => ⟨0, true⟩
  | .term _ => ⟨0, false⟩
  | .call n => ⟨(s n).rank + 1, (s n).nullable⟩
  | .seq l r => (profile s leaf l).seq (profile s leaf r)
  | .choice l r => (profile s leaf l).choice (profile s leaf r)
  | .neg e => ⟨(profile s leaf e).rank, mayFail e⟩
  | .bind e _ => profile s leaf e
  | .extra a => leaf a

abbrev templateProfile (s : Signature) := profile s s
abbrev exprProfile (s : Signature) : Expr → Profile := profile s (fun _ => ⟨0, true⟩)

/-- Check every potential write, including those behind a consuming prefix. -/
def writesOK (s : Signature) (leaf : α → Profile) (ok : α → Bool) : Tree α → Bool
  | .empty | .term _ | .call _ => true
  | .seq l r | .choice l r => writesOK s leaf ok l && writesOK s leaf ok r
  | .neg e => writesOK s leaf ok e
  | .bind e n => writesOK s leaf ok e && (!(profile s leaf e).nullable || (s n).nullable)
  | .extra a => ok a

def templateOK (s : Signature) (n : Nonterminal) (u : Template) : Bool :=
  writesOK s s (fun _ => true) u && decide ((templateProfile s u).Fits (s n))

abbrev exprOK (s : Signature) : Expr → Bool :=
  writesOK s (fun _ => ⟨0, true⟩) (fun (n, u) => templateOK s n u)

def Models (s : Signature) (g : Rules) : Prop :=
  ∀ n, exprOK s (g n) = true ∧ (exprProfile s (g n)).Fits (s n)

private theorem models_install (hg : Models s g) (hv : exprOK s e = true)
    (hp : (exprProfile s e).Fits (s n)) : Models s (install g n e) := by
  intro m
  by_cases h : m = n
  · subst m; simpa [install] using And.intro hv hp
  · simpa [install, h] using hg m

/-- Copied bodies can use less of their allowance than the source declares. -/
private theorem resolve_fits (hg : Models s g) (u : Template) :
    (exprProfile s (resolve g u)).Fits (templateProfile s u) := by
  induction u with
  | extra n => exact (hg n).2
  | seq l r il ir => exact Profile.seq_mono il ir
  | choice l r il ir => exact Profile.choice_mono il ir
  | neg e ih => exact ⟨ih.1, resolve_mayFail g e⟩
  | bind e n ih => exact ih
  | _ => exact .refl _

private theorem resolve_ok (hg : Models s g) (u : Template)
    (hu : writesOK s s (fun _ => true) u = true) : exprOK s (resolve g u) = true := by
  induction u with
  | extra n => exact (hg n).1
  | seq l r il ir | choice l r il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hu
    exact Bool.and_eq_true_iff.mpr ⟨il hl, ir hr⟩
  | neg e ih => exact ih hu
  | bind e n ih =>
    obtain ⟨he, hn⟩ := Bool.and_eq_true_iff.mp hu
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ih he, ?_⟩
    have hf := (resolve_fits hg e).2
    change (!(exprProfile s (resolve g e)).nullable || (s n).nullable) = true
    change (!(templateProfile s e).nullable || (s n).nullable) = true at hn
    cases h : (exprProfile s (resolve g e)).nullable <;> simp_all
  | _ => rfl

private theorem models_write (hg : Models s g) (hu : templateOK s n u = true) :
    Models s (install g n (resolve g u)) := by
  obtain ⟨hw, hp⟩ := Bool.and_eq_true_iff.mp hu
  exact models_install hg (resolve_ok hg u hw) ((resolve_fits hg u).trans (of_decide_eq_true hp))

private theorem literal_ok (s : Signature) (p : List Terminal) :
    exprOK s (literal p) = true := by
  induction p <;> simp_all [literal, exprOK, writesOK]

private theorem literal_profile (s : Signature) (p : List Terminal) :
    exprProfile s (literal p) = ⟨0, p.isEmpty⟩ := by
  cases p <;> rfl

/-- What a finite derivation establishes about the input and the next grammar. -/
def Post (s : Signature) (p : Profile) (x : List Terminal) : Result → Prop
  | .fail => True
  | .hit matched rest g =>
    x = matched ++ rest ∧ Models s g ∧ (matched = [] → p.nullable = true)

theorem Step.preserves (h : Step g e x o) (hg : Models s g) (he : exprOK s e = true) :
    Post s (exprProfile s e) x o := by
  induction h with
  | empty => exact ⟨rfl, hg, fun _ => rfl⟩
  | write => exact ⟨rfl, models_write hg he, fun _ => rfl⟩
  | termHit => exact ⟨rfl, hg, by simp⟩
  | termMiss | termEnd | seqMissLeft | seqMissRight | negMiss | bindMiss => trivial
  | @call g n x o h ih =>
    have hb := ih hg (hg n).1
    cases o with
    | fail => trivial
    | hit p y g₁ => exact ⟨hb.1, hb.2.1, (hg n).2.2 ∘ hb.2.2⟩
  | @seqHit g l x p y g₁ r q z g₂ _ _ il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨hp, hg₁, hn₁⟩ := il hg hl
    obtain ⟨hq, hg₂, hn₂⟩ := ir hg₁ hr
    refine ⟨by simp [hp, hq, List.append_assoc], hg₂, ?_⟩
    intro h
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨hn₁ h₁, hn₂ h₂⟩
  | choiceHit _ ih =>
    obtain ⟨hp, hg₁, hn⟩ := ih hg (Bool.and_eq_true_iff.mp he).1
    exact ⟨hp, hg₁, fun h => Bool.or_eq_true_iff.mpr (.inl (hn h))⟩
  | @choiceNext _ _ _ r o _ _ _ ir =>
    have hb := ir hg (Bool.and_eq_true_iff.mp he).2
    cases o with
    | fail => trivial
    | hit p y g₁ =>
      exact ⟨hb.1, hb.2.1, fun h => Bool.or_eq_true_iff.mpr (.inr (hb.2.2 h))⟩
  | negHit h _ => exact ⟨rfl, hg, fun _ => step_mayFail h⟩
  | @bindHit g e x p y g₁ n _ ih =>
    obtain ⟨hb, hn⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨hp, hg₁, hnull⟩ := ih hg hb
    refine ⟨hp, models_install hg₁ (literal_ok s p) ?_, hnull⟩
    rw [literal_profile]
    refine ⟨Nat.zero_le _, ?_⟩
    cases p with
    | nil =>
      have := hnull rfl
      change (!(exprProfile s e).nullable || (s n).nullable) = true at hn
      simpa [this] using hn
    | cons => simp

/-- Any expression respecting the signature handles every finite input in any
grammar satisfying it. No check of the grammar is performed while parsing. -/
theorem terminates (s : Signature) (g : Rules) (e : Expr) (x : List Terminal)
    (hg : Models s g) (he : exprOK s e = true) : ∃ o, Step g e x o := by
  cases e with
  | empty => exact ⟨_, .empty⟩
  | term c =>
    cases x with
    | nil => exact ⟨_, .termEnd⟩
    | cons d ds =>
      by_cases h : c = d
      · subst d; exact ⟨_, .termHit⟩
      · exact ⟨_, .termMiss h⟩
  | call n =>
    have bound := (hg n).2.1
    obtain ⟨o, h⟩ := terminates s g (g n) x hg (hg n).1
    exact ⟨o, .call h⟩
  | seq l r =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨o, first⟩ := terminates s g l x hg hl
    cases o with
    | fail => exact ⟨_, .seqMissLeft first⟩
    | hit p y g₁ =>
      obtain ⟨hp, hg₁, hn⟩ := first.preserves hg hl
      obtain ⟨o, second⟩ := terminates s g₁ r y hg₁ hr
      cases o with
      | fail => exact ⟨_, .seqMissRight first second⟩
      | hit => exact ⟨_, .seqHit first second⟩
  | choice l r =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨o, first⟩ := terminates s g l x hg hl
    cases o with
    | hit => exact ⟨_, .choiceHit first⟩
    | fail =>
      obtain ⟨o, second⟩ := terminates s g r x hg hr
      exact ⟨o, .choiceNext first second⟩
  | neg body =>
    obtain ⟨o, h⟩ := terminates s g body x hg he
    cases o with
    | fail => exact ⟨_, .negHit h⟩
    | hit => exact ⟨_, .negMiss h⟩
  | bind body n =>
    obtain ⟨o, h⟩ := terminates s g body x hg (Bool.and_eq_true_iff.mp he).1
    cases o with
    | fail => exact ⟨_, .bindMiss h⟩
    | hit => exact ⟨_, .bindHit h⟩
  | extra a => exact ⟨_, .write⟩
termination_by (x.length, (exprProfile s e).rank, sizeOf e)
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals simp [Prod.lex_def, exprProfile, profile, Profile.seq, Profile.choice] at *
  all_goals try omega
  · by_cases hn : (exprProfile s l).nullable = true <;> simp_all [exprProfile] <;> omega
  · cases p <;> simp_all <;> omega

/-- A finite, annotated production list. As in the prototype, lookup takes the
first matching production and a missing name denotes ε. -/
structure Production where
  name : Nonterminal
  body : Expr
  bound : Profile

namespace Production

private def find (ds : List Production) (n : Nonterminal) : Option Production :=
  ds.find? (fun d => d.name == n)

def signature (ds : List Production) : Signature :=
  fun n => ((find ds n).map Production.bound).getD ⟨0, true⟩

def rules (ds : List Production) : Rules :=
  fun n => ((find ds n).map Production.body).getD .empty

def check (ds : List Production) : Bool :=
  let s := signature ds
  ds.all fun d => exprOK s d.body && decide ((exprProfile s d.body).Fits (s d.name))

theorem check_models {ds : List Production} (hc : check ds = true) :
    Models (signature ds) (rules ds) := by
  intro n
  cases h : find ds n with
  | none =>
    simp [rules, signature, h, exprOK, writesOK, exprProfile, profile, Profile.Fits]
  | some d =>
    have hmem := List.mem_of_find?_eq_some h
    have heq : d.name = n := eq_of_beq (List.find?_some (p := fun d : Production => d.name == n) h)
    obtain ⟨hw, hp⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc d hmem)
    simpa only [rules, h, Option.map_some, Option.getD_some, heq] using
      And.intro hw (of_decide_eq_true hp)

theorem check_terminates {ds : List Production} (hc : check ds = true)
    (n : Nonterminal) (x : List Terminal) : ∃ o, Step (rules ds) (.call n) x o :=
  terminates _ _ _ _ (check_models hc) rfl

end Production
end PEG.Extension
