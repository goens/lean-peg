import PEG.Extension.Core
import Std.Data.HashMap.Lemmas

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
def mayFail : Tree α β → Bool
  | .empty => false
  | .seq l r _ => mayFail l || mayFail r
  | .choice l r => mayFail l && mayFail r
  | .bind e _ | .scope _ e | .capture e => mayFail e
  | _ => true

private theorem resolve_mayFail (leaf : α → Expr) (u : Tree α Empty) :
    mayFail (resolveWith leaf u) = true → mayFail u = true := by
  induction u <;> simp_all [resolveWith, mayFail] <;> grind

private theorem step_mayFail (h : Step g e x .fail) : mayFail e = true := by
  generalize heq : Result.fail = o at h
  induction h <;> cases heq <;> simp_all [mayFail]

/-- Grade a tree using the designated meaning of its extra leaves. A snapshot
inherits the source body's bound. A live call charges one additional rank. -/
def profile (s : Signature) (leaf : α → Profile) : Tree α β → Profile
  | .empty => ⟨0, true⟩
  | .term _ => ⟨0, false⟩
  | .call n => ⟨(s n).rank + 1, (s n).nullable⟩
  | .seq l r _ => (profile s leaf l).seq (profile s leaf r)
  | .choice l r => (profile s leaf l).choice (profile s leaf r)
  | .neg e => ⟨(profile s leaf e).rank, mayFail e⟩
  | .bind e _ | .scope _ e | .capture e | .onResult e _ => profile s leaf e
  | .extra a => leaf a

abbrev templateProfile (s : Signature) : Template → Profile := profile s s
abbrev exprProfile (s : Signature) : Expr → Profile := profile s (fun _ => ⟨0, true⟩)

/-- Check every potential write, including those behind a consuming prefix. -/
def writesOK (s : Signature) (leaf : α → Profile) (ok : α → Bool) (actionOK : β → Bool) :
    Tree α β → Bool
  | .empty | .term _ | .call _ => true
  | .seq l r _ | .choice l r => writesOK s leaf ok actionOK l && writesOK s leaf ok actionOK r
  | .neg e | .scope _ e | .capture e => writesOK s leaf ok actionOK e
  | .bind e n => writesOK s leaf ok actionOK e && (!(profile s leaf e).nullable || (s n).nullable)
  | .extra a => ok a
  | .onResult e a => writesOK s leaf ok actionOK e && actionOK a

def checkTemplate (s : Signature) (leaf : α → Profile) (n : Nonterminal) (u : Tree α Empty) : Bool :=
  writesOK s leaf (fun _ => true) Empty.elim u && decide ((profile s leaf u).Fits (s n))

abbrev templateOK (s : Signature) := checkTemplate s s

def resultProfile (s : Signature) : ResultRef → Profile
  | .snapshot n => s n
  | .spelling => ⟨0, true⟩

def Update.check (test : Nonterminal → Tree α → Bool) : Update α → Bool
  | .fixed n u => test n u
  | .reflected _ => false

abbrev exprOK (s : Signature) : Expr → Bool :=
  writesOK s (fun _ => ⟨0, true⟩) (Update.check (templateOK s))
    (Update.check (checkTemplate s (resultProfile s)))

def Models (s : Signature) (g : Rules) : Prop :=
  ∀ n, exprOK s (g n) = true ∧ (exprProfile s (g n)).Fits (s n)

private theorem models_install (hg : Models s g) (hv : exprOK s e = true)
    (hp : (exprProfile s e).Fits (s n)) : Models s (install g n e) := by
  intro m
  by_cases h : m = n
  · subst m; simpa [install] using And.intro hv hp
  · simpa [install, h] using hg m

private theorem models_restore (hg : Models s g) (hh : Models s h) (ns : List Nonterminal) :
    Models s (restore ns g h) := by
  intro n
  unfold restore
  split
  · exact hg n
  · exact hh n

/-- Instantiating a snapshot or a spelling can use less than its static bound. -/
private theorem resolve_fits {leaf : α → Expr} {bound : α → Profile}
    (hf : ∀ a, (exprProfile s (leaf a)).Fits (bound a)) (u : Tree α Empty) :
    (exprProfile s (resolveWith leaf u)).Fits (profile s bound u) := by
  induction u with
  | extra a => exact hf a
  | seq l r k il ir => exact Profile.seq_mono il ir
  | choice l r il ir => exact Profile.choice_mono il ir
  | neg e ih => exact ⟨ih.1, resolve_mayFail leaf e⟩
  | bind _ _ ih | scope _ _ ih | capture _ ih => exact ih
  | onResult _ a _ => exact a.elim
  | _ => exact .refl _

private theorem resolve_ok {leaf : α → Expr} {bound : α → Profile}
    (hf : ∀ a, (exprProfile s (leaf a)).Fits (bound a))
    (hw : ∀ a, exprOK s (leaf a) = true) (u : Tree α Empty)
    (hu : writesOK s bound (fun _ => true) Empty.elim u = true) : exprOK s (resolveWith leaf u) = true := by
  induction u with
  | extra a => exact hw a
  | seq l r _ il ir | choice l r il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hu
    exact Bool.and_eq_true_iff.mpr ⟨il hl, ir hr⟩
  | neg _ ih | scope _ _ ih | capture _ ih => exact ih hu
  | onResult _ a _ => exact a.elim
  | bind e n ih =>
    obtain ⟨he, hn⟩ := Bool.and_eq_true_iff.mp hu
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ih he, ?_⟩
    have fits := (resolve_fits hf e).2
    change (!(exprProfile s (resolveWith leaf e)).nullable || (s n).nullable) = true
    change (!(profile s bound e).nullable || (s n).nullable) = true at hn
    cases h : (exprProfile s (resolveWith leaf e)).nullable <;> simp_all
  | _ => rfl

private theorem models_write {leaf : α → Expr} {bound : α → Profile}
    (hg : Models s g) (hf : ∀ a, (exprProfile s (leaf a)).Fits (bound a))
    (hw : ∀ a, exprOK s (leaf a) = true) (hu : checkTemplate s bound n u = true) :
    Models s (install g n (resolveWith leaf u)) := by
  obtain ⟨hwrites, hp⟩ := Bool.and_eq_true_iff.mp hu
  exact models_install hg (resolve_ok hf hw u hwrites) ((resolve_fits hf u).trans (of_decide_eq_true hp))

private theorem literal_ok (s : Signature) (p : List Terminal) :
    exprOK s (literal p) = true := by
  induction p <;> simp_all [literal, exprOK, writesOK]

private theorem literal_profile (s : Signature) (p : List Terminal) :
    exprProfile s (literal p) = ⟨0, p.isEmpty⟩ := by
  cases p <;> rfl

private theorem models_resultWrite (hg : Models s g)
    (hu : checkTemplate s (resultProfile s) n u = true) (v : Spelling) :
    Models s (install g n (resolveWith (resultLeaf g v) u)) := by
  apply models_write hg _ _ hu
  · intro ref
    cases ref with
    | snapshot n => exact (hg n).2
    | spelling => simp [resultLeaf, literal_profile, resultProfile, Profile.Fits]
  · intro ref
    cases ref with
    | snapshot n => exact (hg n).1
    | spelling => exact literal_ok s v

/-- What a finite derivation establishes about the input and the next grammar. -/
def Post (s : Signature) (p : Profile) (x : List Terminal) : Result → Prop
  | .fail => True
  | .hit matched rest g _ =>
    x = matched ++ rest ∧ Models s g ∧ (matched = [] → p.nullable = true)

theorem Step.preserves (h : Step g e x o) (hg : Models s g) (he : exprOK s e = true) :
    Post s (exprProfile s e) x o := by
  induction h with
  | empty => exact ⟨rfl, hg, fun _ => rfl⟩
  | write => exact ⟨rfl, models_write hg (fun n => (hg n).2) (fun n => (hg n).1) he, fun _ => rfl⟩
  | reflectedWrite | reflectedInvalid => contradiction
  | reflectedResult | reflectedResultInvalid => simp [exprOK, writesOK, Update.check] at he
  | termHit => exact ⟨rfl, hg, by simp⟩
  | termMiss | termEnd | seqMissLeft | seqMissRight | negMiss | bindMiss
  | captureMiss | scopeMiss | resultMiss | resultAbsent => trivial
  | captureHit _ ih => exact ih hg he
  | @scopeHit _ _ _ _ _ _ _ ns _ ih =>
    obtain ⟨hp, hg₁, hn⟩ := ih hg he
    exact ⟨hp, models_restore hg hg₁ ns, hn⟩
  | resultWrite _ ih =>
    obtain ⟨hb, hu⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨hp, hg₁, hn⟩ := ih hg hb
    exact ⟨hp, models_resultWrite hg₁ hu _, hn⟩
  | @call g n x o h ih =>
    have hb := ih hg (hg n).1
    cases o with
    | fail => trivial
    | hit p y g₁ => exact ⟨hb.1, hb.2.1, (hg n).2.2 ∘ hb.2.2⟩
  | @seqHit g l x p y g₁ a r q z g₂ b k _ _ il ir =>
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
  | @bindHit g e x p y g₁ v n _ ih =>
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

/-- The evaluator can carry a persistent production table while deriving steps
in the original function-valued semantics. -/
structure Store (σ : Type) where
  view : σ → Rules
  put : σ → Nonterminal → Expr → σ
  close : List Nonterminal → σ → σ → σ
  view_put : ∀ g n e, view (put g n e) = install (view g) n e
  view_close : ∀ ns g h, view (close ns g h) = restore ns (view g) (view h)

inductive Stored (σ : Type) where
  | fail
  | hit (matched rest : List Terminal) (state : σ) (value : Option Spelling)

def Stored.view (s : Store σ) : Stored σ → Result
  | .fail => .fail
  | .hit p y g v => .hit p y (s.view g) v

private def parseStored (store : Store σ) (s : Signature) (g : σ) (e : Expr) (x : List Terminal)
    (hg : Models s (store.view g)) (he : exprOK s e = true) :
    {o // Step (store.view g) e x (Stored.view store o)} := by
  cases e with
  | empty => exact ⟨.hit [] x g none, .empty⟩
  | term c =>
    cases x with
    | nil => exact ⟨.fail, .termEnd⟩
    | cons d ds =>
      by_cases h : c = d
      · subst d; exact ⟨.hit [c] ds g none, .termHit⟩
      · exact ⟨.fail, .termMiss h⟩
  | call n =>
    have bound := (hg n).2.1
    obtain ⟨o, h⟩ := parseStored store s g (store.view g n) x hg (hg n).1
    exact ⟨o, .call h⟩
  | seq l r k =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨o, first⟩ := parseStored store s g l x hg hl
    cases o with
    | fail => exact ⟨.fail, .seqMissLeft first⟩
    | hit p y g₁ v =>
      obtain ⟨hp, hg₁, hn⟩ := first.preserves hg hl
      obtain ⟨o, second⟩ := parseStored store s g₁ r y hg₁ hr
      cases o with
      | fail => exact ⟨.fail, .seqMissRight first second⟩
      | hit q z g₂ w => exact ⟨.hit (p ++ q) z g₂ (k.select v w), .seqHit first second⟩
  | choice l r =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨o, first⟩ := parseStored store s g l x hg hl
    cases o with
    | hit p y g₁ v => exact ⟨.hit p y g₁ v, .choiceHit first⟩
    | fail =>
      obtain ⟨o, second⟩ := parseStored store s g r x hg hr
      exact ⟨o, .choiceNext first second⟩
  | neg body =>
    obtain ⟨o, h⟩ := parseStored store s g body x hg he
    cases o with
    | fail => exact ⟨.hit [] x g none, .negHit h⟩
    | hit => exact ⟨.fail, .negMiss h⟩
  | bind body n =>
    obtain ⟨o, h⟩ := parseStored store s g body x hg (Bool.and_eq_true_iff.mp he).1
    cases o with
    | fail => exact ⟨.fail, .bindMiss h⟩
    | hit p y g₁ v =>
      exact ⟨.hit p y (store.put g₁ n (literal p)) v, by
        simpa only [Stored.view, store.view_put] using Step.bindHit (n := n) h⟩
  | capture e =>
    obtain ⟨o, h⟩ := parseStored store s g e x hg he
    cases o with
    | fail => exact ⟨.fail, .captureMiss h⟩
    | hit p y g₁ _ => exact ⟨.hit p y g₁ (some p), .captureHit h⟩
  | scope ns e =>
    obtain ⟨o, h⟩ := parseStored store s g e x hg he
    cases o with
    | fail => exact ⟨.fail, .scopeMiss h⟩
    | hit p y g₁ v =>
      exact ⟨.hit p y (store.close ns g g₁) v, by
        simpa only [Stored.view, store.view_close] using Step.scopeHit (ns := ns) h⟩
  | onResult e act =>
    obtain ⟨o, h⟩ := parseStored store s g e x hg (Bool.and_eq_true_iff.mp he).1
    cases o with
    | fail => exact ⟨.fail, .resultMiss h⟩
    | hit p y g₁ value =>
      cases value with
      | none => exact ⟨.fail, .resultAbsent h⟩
      | some v =>
        cases act with
        | reflected op => simp [exprOK, writesOK, Update.check] at he
        | fixed n u =>
          let updated := store.put g₁ n (resolveWith (resultLeaf (store.view g₁) v) u)
          exact ⟨.hit p y updated (some v), by
            simpa only [updated, Stored.view, store.view_put] using Step.resultWrite (n := n) (u := u) h⟩
  | extra a =>
    cases a with
    | reflected op => contradiction
    | fixed n u =>
      exact ⟨.hit [] x (store.put g n (resolve (store.view g) u)) none, by
        simpa only [Stored.view, store.view_put] using Step.write (reflection := true) (g := store.view g) (x := x) (n := n) (u := u)⟩
termination_by (x.length, (exprProfile s e).rank, sizeOf e)
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals simp [Prod.lex_def, exprProfile, profile, Profile.seq, Profile.choice] at *
  all_goals try omega
  · by_cases hn : (exprProfile s l).nullable = true <;> simp_all [exprProfile] <;> omega
  · cases p <;> simp_all <;> omega

/-- Evaluate any certified expression on finite input and produce its derivation. -/
def parse (s : Signature) (g : Rules) (e : Expr) (x : List Terminal)
    (hg : Models s g) (he : exprOK s e = true) : {o // Step g e x o} :=
  let store : Store Rules := ⟨id, install, restore, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  let result := parseStored store s g e x hg he
  ⟨result.val.view store, result.property⟩

theorem terminates (s : Signature) (g : Rules) (e : Expr) (x : List Terminal)
    (hg : Models s g) (he : exprOK s e = true) : ∃ o, Step g e x o :=
  let r := parse s g e x hg he
  ⟨r.val, r.property⟩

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

abbrev Table := Std.HashMap Nonterminal Expr

def lookup (g : Table) : Rules := fun n => g[n]?.getD .empty

private theorem lookup_insert (g : Table) (n : Nonterminal) (e : Expr) :
    lookup (g.insert n e) = install (lookup g) n e := by
  funext k
  simp only [lookup, install, Std.HashMap.getElem?_insert]
  by_cases h : k = n
  · subst k; simp
  · simp [h, Ne.symm h]

private def closeTable (ns : List Nonterminal) (entry after : Table) : Table :=
  ns.foldr (fun n g => g.insert n (lookup entry n)) after

private theorem lookup_close (ns : List Nonterminal) (entry after : Table) :
    lookup (closeTable ns entry after) = restore ns (lookup entry) (lookup after) := by
  induction ns with
  | nil => funext k; simp [closeTable, restore]
  | cons n ns ih =>
    funext k
    change lookup ((closeTable ns entry after).insert n _) k = _
    rw [lookup_insert, ih]
    by_cases h : k = n <;> simp [install, restore, h]

private def asTable (ds : List Production) : Table :=
  ds.foldr (fun d g => g.insert d.name d.body) ∅

private theorem lookup_table (ds : List Production) : lookup (asTable ds) = rules ds := by
  induction ds with
  | nil => funext k; simp [asTable, lookup, rules, find]
  | cons d ds ih =>
    funext k
    change lookup ((asTable ds).insert d.name d.body) k = _
    rw [lookup_insert, ih]
    by_cases h : d.name = k
    · simp [install, rules, find, h]
    · simp [install, rules, find, h, Ne.symm h]

def tableStore : Store Table := ⟨lookup, Std.HashMap.insert, closeTable, lookup_insert, lookup_close⟩

/-- Run the same certified evaluator with a finite table. Updating a typedef
or closing a scope keeps lookups of unrelated productions constant-sized. -/
def parseExpr (ds : List Production) (hc : check ds = true) (e : Expr) (x : List Terminal)
    (he : exprOK (signature ds) e = true) : {o // Step (rules ds) e x o} :=
  let store := tableStore
  let hg : Models (signature ds) (lookup (asTable ds)) := lookup_table ds ▸ check_models hc
  let result := parseStored store (signature ds) (asTable ds) e x hg he
  ⟨result.val.view store, by simpa only [store, tableStore, lookup_table] using result.property⟩

/-- Evaluate a named production in a certified grammar, with its big-step derivation. -/
def parseCall (ds : List Production) (hc : check ds = true) (n : Nonterminal) (x : List Terminal) :
    {o // Step (rules ds) (.call n) x o} :=
  parseExpr ds hc (.call n) x rfl

theorem check_terminates {ds : List Production} (hc : check ds = true)
    (n : Nonterminal) (x : List Terminal) : ∃ o, Step (rules ds) (.call n) x o :=
  terminates _ _ _ _ (check_models hc) rfl

end Production
end PEG.Extension
