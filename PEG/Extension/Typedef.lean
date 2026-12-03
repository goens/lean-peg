import PEG.Extension.Termination

/-! A constrained C grammar for testing declared names and their lifetime.
An input is a block body with declarations followed by nested blocks. The only built-in type is int.
The declarator subset has names, pointers, parentheses and one optional
function suffix at each level. Parameters may be unnamed or named. -/
namespace PEG.Extension.Typedef

private abbrev ref : Nonterminal → Expr := Tree.call
local infixr:60 " ／ " => Tree.choice
local infixr:65 " ⬝ " => Tree.seq

private def chars (cs : String) : Expr :=
  cs.toList.foldr (fun c rest => Tree.term c ／ rest) (.neg .empty)

private def letters := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_"
private def token (s : String) : Expr := literal s.toList ⬝ ref `Whitespace
private def word (s : String) : Expr := literal s.toList ⬝ .neg (ref `IdContinue)
private def keyword (s : String) : Expr := word s ⬝ ref `Whitespace

private def repeatRule (n : Nonterminal) (item : Expr) (rank : Nat) : Production :=
  ⟨n, (item ⬝ ref n) ／ .empty, ⟨rank, true⟩⟩

private def name : Expr :=
  let raw := .neg (word "int" ／ word "typedef") ⬝ chars letters ⬝ ref `IdTail
  .seq (.capture raw) (ref `Whitespace) .left

private def declarator : Expr :=
  let parens := Tree.seq (token "(") (.seq (ref `Declarator) (token ")") .left) .right
  let direct := Tree.seq (ref `Name ／ parens) (ref `FunctionSuffix ／ .empty) .left
  (.seq (token "*") (ref `Declarator) .right) ／ direct

/-- Each new alternative checks the boundary before it can win prioritized
choice. This permits names with a common prefix in either declaration order. -/
private def spellingWord : ResultTemplate :=
  Tree.extra ResultRef.spelling ⬝ .neg (.call `IdContinue)

private def oldTypeNames : ResultTemplate := .extra (.snapshot `TypeName)

private def defineType : Expr :=
  .writeResult (ref `Declarator) `TypeName (spellingWord ／ oldTypeNames)

private def defineObject : Expr :=
  .writeResult (ref `Declarator) `TypeName (.neg spellingWord ⬝ oldTypeNames)

def grammar : List Production := [
  ⟨`IdContinue, chars (letters ++ "0123456789"), ⟨0, false⟩⟩,
  repeatRule `IdTail (ref `IdContinue) 1,
  repeatRule `Whitespace (chars " \n\t\r") 0,
  ⟨`Name, name, ⟨0, false⟩⟩,
  ⟨`TypeName, .neg .empty, ⟨1, true⟩⟩,
  ⟨`Type, keyword "int" ／ (ref `TypeName ⬝ ref `Whitespace), ⟨2, true⟩⟩,
  ⟨`Declarator, declarator, ⟨1, false⟩⟩,
  ⟨`Parameter, ref `Type ⬝ (defineObject ／ token "*" ／ .empty), ⟨3, true⟩⟩,
  repeatRule `MoreParams (token "," ⬝ ref `Parameter) 0,
  ⟨`FunctionSuffix, token "(" ⬝ .scope [`TypeName] ((ref `Parameter ⬝ ref `MoreParams) ／ .empty) ⬝ token ")",
    ⟨0, false⟩⟩,
  repeatRule `MoreTypes (token "," ⬝ defineType) 0,
  repeatRule `MoreObjects (token "," ⬝ defineObject) 0,
  ⟨`Declaration,
    (keyword "typedef" ⬝ ref `Type ⬝ defineType ⬝ ref `MoreTypes ⬝ token ";") ／
    (ref `Type ⬝ defineObject ⬝ ref `MoreObjects ⬝ token ";"), ⟨3, false⟩⟩,
  ⟨`Block, token "{" ⬝ .scope [`TypeName] (ref `Items) ⬝ token "}", ⟨0, false⟩⟩,
  repeatRule `Declarations (ref `Declaration) 4,
  repeatRule `Blocks (ref `Block) 1,
  ⟨`Items, ref `Declarations ⬝ ref `Blocks, ⟨5, true⟩⟩,
  ⟨`Program, ref `Whitespace ⬝ ref `Items, ⟨6, true⟩⟩]

set_option maxRecDepth 8192 in
theorem certified : Production.check grammar = true := by decide

/-- Items may stop before malformed input. Accept only if the entire input matched. -/
def accepts (input : String) : Bool :=
  match (Production.parseCall grammar certified `Program input.toList).val with
  | .hit _ [] _ _ => true
  | _ => false

/-- The executable whole-input check recognizes exactly complete derivations. -/
theorem accepts_iff (input : String) : accepts input = true ↔
    ∃ g v, Step (Production.rules grammar) (.call `Program) input.toList (.hit input.toList [] g v) := by
  let parsed := Production.parseCall grammar certified `Program input.toList
  have h := parsed.property
  unfold accepts
  generalize parsed.val = o at h ⊢
  constructor
  · intro done
    cases o with
    | fail => contradiction
    | hit p rest g v =>
      cases rest with
      | cons => contradiction
      | nil =>
        have consumed : input.toList = p := by
          simpa using (h.preserves (Production.check_models certified) rfl).1
        subst p
        exact ⟨g, v, h⟩
  · rintro ⟨g, v, full⟩
    rw [h.deterministic full]

/-- Extract the spelling from one complete declarator. -/
def declaredName (input : String) : Option String :=
  match (Production.parseCall grammar certified `Declarator input.toList).val with
  | .hit _ [] _ v => v.map String.ofList
  | _ => none

#guard declaredName "(*Handler)(int argument)" == some "Handler"
#guard declaredName "Outer(int (*callback)(int inner))" == some "Outer"
#guard accepts "typedef int F(int x); F f;"
#guard !accepts "typedef int F(int x); x f;"
#guard accepts "typedef int T; typedef int F(int T); T stillVisible;"
#guard !accepts "typedef int T; typedef int F(int T, T x);"
#guard accepts "typedef int T, (*F)(T *); F fp; T t;"
#guard accepts "typedef int Tall,T; Tall a; T b;"
#guard !accepts "typedef int T; TT a;"

-- Local additions, ordinary-name shadowing, and restoration across two exits.
#guard accepts "typedef int T; {typedef int U; U u;} {T t;}"
#guard !accepts "typedef int T; {typedef int U; U u;} {U escaped;}"
#guard accepts "typedef int T; {int T; {typedef int T; T x;}} {T y;}"
#guard !accepts "typedef int T; {int T; {typedef int T; T x;} {T y;}}"
#guard !accepts "{typedef int U;} {U x;}"
#guard !accepts "typedef int T; {T x;"

end PEG.Extension.Typedef
