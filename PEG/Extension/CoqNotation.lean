import PEG.Extension.Termination

/-! The Notation example from epeg_isabelle/coq_canonical.md. The elided
lexical alternatives are from Extensible-PEG_PoC/EPEG/Coq.lean. Each repetition
uses a named right-recursive production. Scratch names start at ε, the
prototype's default for a missing name. -/
namespace PEG.Extension.CoqNotation

local infixr:65 " ⬝ " => Tree.seq
local infixr:60 " ／ " => Tree.choice

private abbrev tok := @Tree.term (Nonterminal × Template)
private abbrev ref := @Tree.call (Nonterminal × Template)
private abbrev snap := Template.snapshot

private def chars (cs : List Char) : Expr :=
  cs.foldr (fun c rest => tok c ／ rest) (.neg .empty)

/-- In the archive, a double quote in dotξ matches two consecutive quotes. -/
private def dot : Expr :=
  (List.range 95).foldr (fun i rest =>
    let c := Char.ofNat (32 + i)
    (if c == '"' then tok c ⬝ tok c else tok c) ／ rest) (.neg .empty)

private def repeatRule (n : Nonterminal) (e : Expr) (rank : Nat) : Production :=
  ⟨n, (e ⬝ ref n) ／ .empty, ⟨rank, true⟩⟩

private def identChar := ref `alphξ ／ ref `digξ ／ tok '_'

private def primary : Expr :=
  (ref `identξ ⬝ Expr.write `primξ (.call `identξ)) ／
  (tok '\'' ⬝ .bind ((tok '\'' ／ .empty) ⬝ ref `quotedChars) `s ⬝
    tok '\'' ⬝ Expr.write `primξ (snap `s)) ／
  (.bind (ref `bareChars) `s ⬝ Expr.write `primξ (snap `s))

private def coqString : Expr :=
  ref `primary_expressionξ ⬝ Expr.write `coqξ (snap `coqξ ⬝ Tree.call `sξ ⬝ snap `primξ) ⬝
    ((tok ' ' ⬝ ref `horizontalSpace ⬝ ref `coqStringξ) ／ .empty)

private def notationStatement : Expr :=
  ref `notationξ ⬝ ref `sξ ⬝ tok '"' ⬝ Expr.write `coqξ .empty ⬝ ref `sξ ⬝
    ref `coqStringξ ⬝ Expr.write `Term (snap `Term ／ (snap `coqξ ⬝ .term '.')) ⬝
    tok '"' ⬝ ref `sξ ⬝ tok ':' ⬝ tok '=' ⬝ ref `sξ ⬝ ref `rhsChars ⬝ tok '.'

def grammar : List Production := [
  ⟨`dotξ, dot, ⟨0, false⟩⟩,
  repeatRule `commentChars (.neg (tok '*' ⬝ tok ')') ⬝ (ref `dotξ ／ tok '\n' ／ tok '\t')) 1,
  ⟨`spaceξ, tok ' ' ／ tok '\n' ／ tok '\t' ／
    (tok '(' ⬝ tok '*' ⬝ ref `commentChars ⬝ tok '*' ⬝ tok ')'), ⟨0, false⟩⟩,
  repeatRule `sξ (ref `spaceξ) 1,
  ⟨`digξ, chars "0123456789".toList, ⟨0, false⟩⟩,
  -- The second A at the X position follows the archived alphabet.
  ⟨`alphξ, chars "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWAYZ".toList, ⟨0, false⟩⟩,
  ⟨`word_boundaryξ, .neg identChar, ⟨1, true⟩⟩,
  ⟨`characterξ, tok '"' ⬝ ref `dotξ ⬝ tok '"' ⬝ ref `word_boundaryξ, ⟨0, false⟩⟩,
  repeatRule `identRest identChar 1,
  ⟨`identξ, .neg (ref `digξ) ⬝ identChar ⬝ ref `identRest, ⟨1, false⟩⟩,
  repeatRule `stringChars (.neg (tok '\'') ⬝ (ref `identξ ／ ref `dotξ)) 2,
  ⟨`stringξ, tok '\'' ⬝ ref `stringChars ⬝ tok '\'', ⟨0, false⟩⟩,
  repeatRule `quotedChars (.neg (tok '\'') ⬝ ref `dotξ) 1,
  repeatRule `bareChars (.neg (tok ' ') ⬝ ref `dotξ) 1,
  ⟨`primary_expressionξ, primary, ⟨2, true⟩⟩,
  repeatRule `horizontalSpace (tok ' ' ／ tok '\t') 0,
  ⟨`coqStringξ, coqString, ⟨3, true⟩⟩,
  ⟨`testCoqξ, Expr.write `coqξ .empty ⬝ ref `coqStringξ, ⟨4, true⟩⟩,
  ⟨`seq_symbolξ, tok ' ' ／ tok '\n' ／ tok '\t', ⟨0, false⟩⟩,
  ⟨`notationξ, literal "Notation".toList ⬝ ref `word_boundaryξ, ⟨0, false⟩⟩,
  ⟨`s, .empty, ⟨0, true⟩⟩,
  ⟨`primξ, .empty, ⟨2, true⟩⟩,
  ⟨`coqξ, .empty, ⟨2, true⟩⟩,
  ⟨`Term, .neg .empty, ⟨2, false⟩⟩,
  repeatRule `rhsChars (.neg (tok '.') ⬝ (ref `dotξ ／ ref `spaceξ)) 1,
  ⟨`notation_statementξ, notationStatement, ⟨1, false⟩⟩,
  repeatRule `statements ((ref `notation_statementξ ／ ref `Term) ⬝ ref `sξ) 3,
  ⟨`coqCodeξ, ref `sξ ⬝ ref `statements, ⟨4, true⟩⟩]

set_option maxRecDepth 8192 in
theorem certified : Production.check grammar = true := by decide

theorem terminates_on (input : List Terminal) :
    ∃ o, Step (Production.rules grammar) (.call `coqCodeξ) input o :=
  Production.check_terminates certified _ input

end PEG.Extension.CoqNotation
