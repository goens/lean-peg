import PEG.Basic

/-! Single-target ePEGs with reflection, returned spellings and scoped productions. -/
namespace PEG.Extension

abbrev Spelling := List Terminal

/-- Which child supplies the returned spelling of a successful sequence. -/
inductive Keep where
  | neither | left | right
  deriving DecidableEq

def Keep.select : Keep → Option Spelling → Option Spelling → Option Spelling
  | .neither, _, _ => none
  | .left, v, _ => v
  | .right, _, v => v

/-- Shared parser and update-template syntax. Templates permit references at
leaves. Explicit μ-writes occur only in parser expressions. -/
inductive Tree (α : Type) (action : Type := Empty) where
  | empty
  | term (c : Terminal)
  | call (name : Nonterminal)
  | seq (left right : Tree α action) (keep : Keep := .neither)
  | choice (left right : Tree α action)
  | neg (body : Tree α action)
  | bind (body : Tree α action) (target : Nonterminal)
  | capture (body : Tree α action)
  | scope (names : List Nonterminal) (body : Tree α action)
  | extra (a : α)
  | onResult (body : Tree α action) (useValue : action)
  deriving DecidableEq

inductive ResultRef where
  | snapshot (n : Nonterminal)
  | spelling
  deriving DecidableEq

abbrev Template := Tree Nonterminal
abbrev ResultTemplate := Tree ResultRef
/-- The extra leaves of an open template either have their usual meaning or
splice a live call whose name is stored in a production. -/
inductive OpenRef (α : Type) where
  | plain (a : α)
  | nu (slot : Nonterminal)
  deriving DecidableEq

inductive Target where
  | fixed (name : Nonterminal)
  | nu (slot : Nonterminal)
  deriving DecidableEq

/-- Traverse a template once. Snapshot replacements are opaque to this pass. -/
def traverseTemplate (leaf : α → Option (Tree β act)) : Tree α Empty → Option (Tree β act)
  | .empty => some .empty
  | .term c => some (.term c)
  | .call n => some (.call n)
  | .seq l r k => return .seq (← traverseTemplate leaf l) (← traverseTemplate leaf r) k
  | .choice l r => return .choice (← traverseTemplate leaf l) (← traverseTemplate leaf r)
  | .neg e => return .neg (← traverseTemplate leaf e)
  | .bind e n => return .bind (← traverseTemplate leaf e) n
  | .scope ns e => return .scope ns (← traverseTemplate leaf e)
  | .capture e => return .capture (← traverseTemplate leaf e)
  | .extra a => leaf a
  | .onResult _ a => nomatch a

def fixedTemplate? (u : Tree (OpenRef α)) : Option (Tree α) :=
  traverseTemplate (fun | .plain a => some (.extra a) | .nu _ => none) u

/-- An update containing at least one ν. The last premise distinguishes a
reflective RHS at a fixed target from an ordinary fixed update. -/
inductive Reflection (α : Type) where
  | target (slot : Nonterminal) (rhs : Tree (OpenRef α))
  | body (name : Nonterminal) (rhs : Tree (OpenRef α)) (usesNu : fixedTemplate? rhs = none)
  deriving DecidableEq

inductive Update (α : Type) where
  | fixed (name : Nonterminal) (rhs : Tree α)
  | reflected (op : Reflection α)
  deriving DecidableEq

def Update.ofTemplate (target : Target) (u : Tree (OpenRef α)) : Update α :=
  match target with
  | .nu s => .reflected (.target s u)
  | .fixed n => match h : fixedTemplate? u with
    | some t => .fixed n t
    | none => .reflected (.body n u h)

abbrev Expr := Tree (Update Nonterminal) (Update ResultRef)
abbrev Rules := Nonterminal → Expr

def Expr.write (name : Nonterminal) (u : Template) : Expr := .extra (.fixed name u)
def Template.snapshot (name : Nonterminal) : Template := .extra name

/-- Parse the producer, then splice its returned spelling into the update.
Other template references see the grammar returned by the producer. -/
def Expr.writeResult (producer : Expr) (target : Nonterminal) (u : ResultTemplate) : Expr :=
  .onResult producer (.fixed target u)

def Expr.update (target : Target) (u : Tree (OpenRef Nonterminal)) : Expr :=
  .extra (Update.ofTemplate target u)

def Expr.updateResult (producer : Expr) (target : Target) (u : Tree (OpenRef ResultRef)) : Expr :=
  .onResult producer (Update.ofTemplate target u)

def install (g : Rules) (target : Nonterminal) (body : Expr) : Rules :=
  fun n => if n = target then body else g n

/-- End a scope. Only the listed names recover their entry productions. -/
def restore (names : List Nonterminal) (entry after : Rules) : Rules :=
  fun n => if n ∈ names then entry n else after n

def literal : Spelling → Expr
  | [] => .empty
  | c :: cs => .seq (.term c) (literal cs)

/-- Substitute template leaves once. Live calls in copied productions stay live. -/
def resolveWith (leaf : α → Expr) : Tree α Empty → Expr
  | .empty => .empty
  | .term c => .term c
  | .call n => .call n
  | .seq l r k => .seq (resolveWith leaf l) (resolveWith leaf r) k
  | .choice l r => .choice (resolveWith leaf l) (resolveWith leaf r)
  | .neg e => .neg (resolveWith leaf e)
  | .bind e n => .bind (resolveWith leaf e) n
  | .scope ns e => .scope ns (resolveWith leaf e)
  | .capture e => .capture (resolveWith leaf e)
  | .extra a => leaf a
  | .onResult _ a => nomatch a

abbrev resolve (g : Rules) := resolveWith g

def resultLeaf (g : Rules) (v : Spelling) : ResultRef → Expr
  | .snapshot n => g n
  | .spelling => literal v

/-- Inverse of the canonical literal encoding used by δ. Inspect syntax only. -/
def literalSpelling? : Expr → Option Spelling
  | .empty => some []
  | .seq (.term c) r .neither => (literalSpelling? r).map (c :: ·)
  | _ => none

@[simp] theorem literalSpelling?_literal (w : Spelling) : literalSpelling? (literal w) = some w := by
  induction w <;> simp_all [literal, literalSpelling?]

/-- Reflection uses nonempty spellings as flat names. An unset slot denotes ε. -/
def reflectedName? (g : Rules) (s : Nonterminal) : Option Nonterminal :=
  match literalSpelling? (g s) with
  | some (c :: cs) => some (Lean.Name.mkSimple (String.ofList (c :: cs)))
  | _ => none

def Reflection.resolve? (op : Reflection α) (g : Rules) (leaf : α → Expr) : Option (Nonterminal × Expr) :=
  let build n u := (traverseTemplate (fun
    | .plain a => some (leaf a)
    | .nu slot => (reflectedName? g slot).map Tree.call) u).map (n, ·)
  match op with
  | .target slot u => (reflectedName? g slot).bind (fun n => build n u)
  | .body n u _ => build n u

/-- Failure carries no state. A hit distinguishes matched input from the
optional spelling explicitly returned by the expression. -/
inductive Result where
  | fail
  | hit (matched rest : List Terminal) (rules : Rules) (value : Option Spelling := none)

inductive StepIn (reflection : Bool) : Rules → Expr → List Terminal → Result → Prop where
  | empty : StepIn reflection g .empty x (.hit [] x g)
  | termHit : StepIn reflection g (.term c) (c :: cs) (.hit [c] cs g)
  | termMiss : c ≠ d → StepIn reflection g (.term c) (d :: ds) .fail
  | termEnd : StepIn reflection g (.term c) [] .fail
  | call : StepIn reflection g (g n) x o → StepIn reflection g (.call n) x o
  | seqHit : StepIn reflection g l x (.hit p y g₁ a) → StepIn reflection g₁ r y (.hit q z g₂ b) →
      StepIn reflection g (.seq l r k) x (.hit (p ++ q) z g₂ (Keep.select k a b))
  | seqMissLeft : StepIn reflection g l x .fail → StepIn reflection g (.seq l r k) x .fail
  | seqMissRight : StepIn reflection g l x (.hit p y g₁ a) → StepIn reflection g₁ r y .fail → StepIn reflection g (.seq l r k) x .fail
  | choiceHit : StepIn reflection g l x (.hit p y g₁ v) → StepIn reflection g (.choice l r) x (.hit p y g₁ v)
  | choiceNext : StepIn reflection g l x .fail → StepIn reflection g r x o → StepIn reflection g (.choice l r) x o
  | negHit : StepIn reflection g e x .fail → StepIn reflection g (.neg e) x (.hit [] x g)
  | negMiss : StepIn reflection g e x (.hit p y g₁ v) → StepIn reflection g (.neg e) x .fail
  | bindHit : StepIn reflection g e x (.hit p y g₁ v) →
      StepIn reflection g (.bind e n) x (.hit p y (install g₁ n (literal p)) v)
  | bindMiss : StepIn reflection g e x .fail → StepIn reflection g (.bind e n) x .fail
  | write : StepIn reflection g (.extra (.fixed n u)) x (.hit [] x (install g n (resolve g u)))
  | captureHit : StepIn reflection g e x (.hit p y g₁ v) → StepIn reflection g (.capture e) x (.hit p y g₁ (some p))
  | captureMiss : StepIn reflection g e x .fail → StepIn reflection g (.capture e) x .fail
  | scopeHit : StepIn reflection g e x (.hit p y g₁ v) → StepIn reflection g (.scope ns e) x (.hit p y (restore ns g g₁) v)
  | scopeMiss : StepIn reflection g e x .fail → StepIn reflection g (.scope ns e) x .fail
  | resultWrite : StepIn reflection g e x (.hit p y g₁ (some v)) →
      StepIn reflection g (.onResult e (.fixed n u)) x (.hit p y (install g₁ n (resolveWith (resultLeaf g₁ v) u)) (some v))
  | resultAbsent : StepIn reflection g e x (.hit p y g₁ none) → StepIn reflection g (.onResult e a) x .fail
  | resultMiss : StepIn reflection g e x .fail → StepIn reflection g (.onResult e a) x .fail

  | reflectedWrite : reflection = true → op.resolve? g g = some (n, u) →
      StepIn reflection g (.extra (.reflected op)) x (.hit [] x (install g n u))
  | reflectedInvalid : reflection = true → op.resolve? g g = none →
      StepIn reflection g (.extra (.reflected op)) x .fail
  | reflectedResult : reflection = true → StepIn reflection g e x (.hit p y g₁ (some v)) →
      op.resolve? g₁ (resultLeaf g₁ v) = some (n, u) →
      StepIn reflection g (.onResult e (.reflected op)) x (.hit p y (install g₁ n u) (some v))
  | reflectedResultInvalid : reflection = true → StepIn reflection g e x (.hit p y g₁ (some v)) →
      op.resolve? g₁ (resultLeaf g₁ v) = none →
      StepIn reflection g (.onResult e (.reflected op)) x .fail

/-- The unrestricted operational semantics. With reflection disabled the
remaining inference rules on fixed syntax are those of the fixed calculus. -/
abbrev Step := StepIn true
abbrev FixedStep := StepIn false

namespace Step
export StepIn (empty termHit termMiss termEnd call seqHit seqMissLeft seqMissRight choiceHit
  choiceNext negHit negMiss bindHit bindMiss write captureHit captureMiss scopeHit scopeMiss
  resultWrite resultAbsent resultMiss reflectedWrite reflectedInvalid reflectedResult reflectedResultInvalid)
end Step

theorem Step.deterministic (h : Step g e x o) (h' : Step g e x o') : o = o' := by
  induction h generalizing o' <;> cases h' <;> grind

end PEG.Extension
