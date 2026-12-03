import PEG.Basic

/-! Single-target ePEGs with optional synthesized spellings and scoped productions. -/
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
abbrev Expr := Tree (Nonterminal × Template) (Nonterminal × ResultTemplate)
abbrev Rules := Nonterminal → Expr

def Expr.write (name : Nonterminal) (u : Template) : Expr := .extra (name, u)
def Template.snapshot (name : Nonterminal) : Template := .extra name

/-- Parse the producer, then splice its returned spelling into the update.
Other template references see the grammar returned by the producer. -/
def Expr.writeResult (producer : Expr) (target : Nonterminal) (u : ResultTemplate) : Expr :=
  .onResult producer (target, u)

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

/-- Failure carries no state. A hit distinguishes matched input from the
optional spelling explicitly returned by the expression. -/
inductive Result where
  | fail
  | hit (matched rest : List Terminal) (rules : Rules) (value : Option Spelling := none)

inductive Step : Rules → Expr → List Terminal → Result → Prop where
  | empty : Step g .empty x (.hit [] x g)
  | termHit : Step g (.term c) (c :: cs) (.hit [c] cs g)
  | termMiss : c ≠ d → Step g (.term c) (d :: ds) .fail
  | termEnd : Step g (.term c) [] .fail
  | call : Step g (g n) x o → Step g (.call n) x o
  | seqHit : Step g l x (.hit p y g₁ a) → Step g₁ r y (.hit q z g₂ b) →
      Step g (.seq l r k) x (.hit (p ++ q) z g₂ (Keep.select k a b))
  | seqMissLeft : Step g l x .fail → Step g (.seq l r k) x .fail
  | seqMissRight : Step g l x (.hit p y g₁ a) → Step g₁ r y .fail → Step g (.seq l r k) x .fail
  | choiceHit : Step g l x (.hit p y g₁ v) → Step g (.choice l r) x (.hit p y g₁ v)
  | choiceNext : Step g l x .fail → Step g r x o → Step g (.choice l r) x o
  | negHit : Step g e x .fail → Step g (.neg e) x (.hit [] x g)
  | negMiss : Step g e x (.hit p y g₁ v) → Step g (.neg e) x .fail
  | bindHit : Step g e x (.hit p y g₁ v) →
      Step g (.bind e n) x (.hit p y (install g₁ n (literal p)) v)
  | bindMiss : Step g e x .fail → Step g (.bind e n) x .fail
  | write : Step g (.extra (n, u)) x (.hit [] x (install g n (resolve g u)))
  | captureHit : Step g e x (.hit p y g₁ v) → Step g (.capture e) x (.hit p y g₁ (some p))
  | captureMiss : Step g e x .fail → Step g (.capture e) x .fail
  | scopeHit : Step g e x (.hit p y g₁ v) → Step g (.scope ns e) x (.hit p y (restore ns g g₁) v)
  | scopeMiss : Step g e x .fail → Step g (.scope ns e) x .fail
  | resultWrite : Step g e x (.hit p y g₁ (some v)) →
      Step g (.onResult e (n, u)) x (.hit p y (install g₁ n (resolveWith (resultLeaf g₁ v) u)) (some v))
  | resultAbsent : Step g e x (.hit p y g₁ none) → Step g (.onResult e a) x .fail
  | resultMiss : Step g e x .fail → Step g (.onResult e a) x .fail

theorem Step.deterministic (h : Step g e x o) (h' : Step g e x o') : o = o' := by
  induction h generalizing o' <;> cases h' <;> grind

end PEG.Extension
