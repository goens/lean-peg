import PEG.Extension.Bounded

/-! The declaration language of the archived Lean metagrammar. Category
declarations, RHS parsing and installation are all ePEG productions. Only the
initial grammar and the choice of entry point are supplied by the host. -/
namespace PEG.Extension.Metacircular

local infixr:65 " ⬝ " => Tree.seq
local infixr:60 " ／ " => Tree.choice

private abbrev ref : Nonterminal → Expr := Tree.call
private abbrev snap := Template.snapshot
private def raw (s : String) := literal s.toList
private def fail : Expr := .neg .empty
private def chars (cs : String) := cs.toList.foldr (fun c rest => Tree.term c ／ rest) fail
private abbrev Rule := Nonterminal × Expr
private def repeatRule (n : Nonterminal) (item : Expr) : Rule := (n, (item ⬝ ref n) ／ .empty)
private def text := String.ofList ((List.range 95).map (fun i => Char.ofNat (32 + i)))
private def ws := ref `Meta.ws
private def save (u : Template) := Expr.write `Meta.body u
private def body := snap `Meta.body

-- Escape alphabet of the archived grammar. A lone printable character
-- between single quotes is also legal (including a quote or backslash).
private def escapes : List (Char × Char) := [
  ('a', Char.ofNat 7), ('b', Char.ofNat 8), ('e', Char.ofNat 27), ('f', Char.ofNat 12),
  ('n', '\n'), ('r', '\r'), ('t', '\t'), ('v', Char.ofNat 11), ('\\', '\\'),
  ('\'', '\''), ('"', '"'), ('?', '?')]

private def lexical : List Rule := [
  (`Meta.startChar, chars "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_ξ"),
  (`Meta.idChar, ref `Meta.startChar ／ chars "0123456789"),
  repeatRule `Meta.idTail (ref `Meta.idChar),
  (`Meta.ident, ref `Meta.startChar ⬝ ref `Meta.idTail ⬝ (raw "!" ／ .empty)),
  (`Meta.boundary, .neg (ref `Meta.idChar ／ raw "!")),
  (`Meta.printable, chars text),
  repeatRule `Meta.lineText (.neg (raw "\n") ⬝ ref `Meta.printable),
  repeatRule `Meta.blockText (.neg (raw "-/") ⬝ (ref `Meta.printable ／ chars "\r\n\t")),
  (`Meta.space, chars " \n\t\r" ／ (raw "--" ⬝ ref `Meta.lineText) ／
    (raw "/-" ⬝ ref `Meta.blockText ⬝ raw "-/")),
  repeatRule `Meta.ws (ref `Meta.space),
  repeatRule `Meta.strText (.neg (raw "\"") ⬝
    ((raw "\\" ⬝ chars (String.ofList (escapes.map Prod.fst))) ／ ref `Meta.printable))]

private def atom : Expr :=
  let copyText e := Expr.writeResult (.capture e) `Meta.body (.extra .spelling)
  let character := raw "'" ⬝ escapes.foldr (fun (code, value) rest =>
    (raw (String.ofList ['\\', code, '\'']) ⬝ save (.term value)) ／ rest)
    (copyText (ref `Meta.printable) ⬝ raw "'")
  let category := .bind (ref `Meta.ident) `Meta.name ⬝
    Expr.update (.fixed `Meta.body) (.extra (.nu `Meta.name))
  (raw "ε" ⬝ save .empty) ／ character ／ (raw "\"" ⬝ copyText (ref `Meta.strText) ⬝ raw "\"") ／
    category ／ (raw "(" ⬝ ws ⬝ ref `Meta.choice ⬝ ws ⬝ raw ")")

/-- The matched text of a starred expression, including its final star, names
its right-recursive helper. Identifiers cannot contain a star. Re-reading the
same text builds the same helper with live category calls. -/
private def postfixExpr : Expr :=
  let mark := ((ws ⬝ raw "*" ⬝ Expr.write `Meta.starred .empty) ／
    Expr.write `Meta.starred (.neg .empty))
  let helper : Tree (OpenRef Nonterminal) :=
    ((.extra (.plain `Meta.body) ⬝ .extra (.nu `Meta.key)) ／ .empty)
  .bind (ref `Meta.prefix ⬝ mark) `Meta.key ⬝
    ((ref `Meta.starred ⬝ Expr.update (.nu `Meta.key) helper ⬝
      Expr.update (.fixed `Meta.body) (.extra (.nu `Meta.key))) ／ .empty)

private def chain (name more acc : Nonterminal) (item separator : Expr)
    (join : Template → Template → Template) : List Rule := [
  (name, .scope [acc] (item ⬝ Expr.write acc body ⬝ ref more ⬝ save (snap acc))),
  repeatRule more (separator ⬝ item ⬝ Expr.write acc (join (snap acc) body))]

private def declareCategory : Expr :=
  let register := Expr.writeResult (.capture (.bind (ref `Meta.ident) `Meta.target)) `Meta.categories
    ((Tree.extra .spelling ⬝ .call `Meta.boundary) ／ .extra (.snapshot `Meta.categories))
  -- A declared category initially has no alternatives. Re-declaration keeps its body.
  raw "declare_syntax_cat" ⬝ ref `Meta.space ⬝ ws ⬝
    (ref `Meta.categories ／ (register ⬝ Expr.update (.nu `Meta.target) (.neg .empty)))

private def syntaxDecl : Expr :=
  raw "syntax" ⬝ ref `Meta.space ⬝ ws ⬝ ref `Meta.choice ⬝ ws ⬝ raw ":" ⬝ ws ⬝
    .bind (ref `Meta.categories) `Meta.target ⬝
    Expr.update (.nu `Meta.target) (.extra (.plain `Meta.body))

private def definitions : List Rule := lexical ++ [
  (`Meta.atom, atom),
  (`Meta.prefix, (raw "!" ⬝ ws ⬝ ref `Meta.atom ⬝ save (.neg body)) ／ ref `Meta.atom),
  (`Meta.postfix, postfixExpr)] ++
  chain `Meta.seq `Meta.moreSeq `Meta.seqAcc (ref `Meta.postfix)
    (ref `Meta.space ⬝ ws) (fun l r => .seq l r) ++
  chain `Meta.choice `Meta.moreChoice `Meta.choiceAcc (ref `Meta.seq)
    (ws ⬝ raw "<|>" ⬝ ws) Tree.choice ++ [
  (`Meta.categories, raw "start_symbolξ" ⬝ ref `Meta.boundary),
  (`start_symbolξ, fail),
  repeatRule `Meta.declarations ((declareCategory ／ syntaxDecl) ⬝ ws),
  (`Meta.program, ws ⬝ ref `Meta.declarations ⬝ ref `start_symbolξ)]

def grammar : Production.Table := .ofList definitions

/-- Whole-input recognition. A cutoff returns none, including inside lookahead
or the first alternative of an ordered choice. -/
def accepts (fuel : Nat) (source : String) : Option Bool :=
  (parseBounded Production.tableStore fuel grammar (.call `Meta.program) source.toList).map fun r =>
    match r.val with
    | .hit _ rest _ _ => rest.isEmpty
    | .fail => false

private def forward := "declare_syntax_cat fresh\nsyntax fresh : start_symbolξ\n"
#guard accepts 250 (forward ++ "syntax 'x' : fresh\nx") == some true
#guard accepts 250 (forward ++ "syntax 'x' : fresh\nsyntax 'y' : fresh\ny") == some true
#guard accepts 250 (forward ++ "syntax 'x' : fresh\nsyntax 'y' : fresh\nx") == some false
#guard accepts 250 (forward ++ "syntax 'x' : undeclared\nx") == some false
#guard accepts 250 (forward ++ "syntax ('a' <|> ε) ('c' <|> 'd')* : fresh\nacdc") == some true
#guard accepts 250 (forward ++ "syntax ('a' <|> ε) ('c' <|> 'd')* : fresh\nace") == some false
#guard accepts 250 (forward ++ "syntax !'z' ('x' 'y'*)* : fresh\nxyyxy") == some true
#guard accepts 250 (forward ++ "syntax !'z' ('x' 'y'*)* : fresh\nz") == some false
#guard accepts 250 (forward ++ "syntax fresh : fresh\nx") == none

#guard accepts 250 (forward ++ "syntax 'x' : fresh\ndeclare_syntax_cat fresh\nx") == some true
#guard accepts 250 (forward ++ "syntax 'x' fresh <|> 'z' : fresh\nxxz") == some true
#guard accepts 250 (forward ++ "syntax \"abc\" : fresh\nabc") == some true
#guard accepts 250 (forward ++ "syntax '\\n' : fresh\n-- next is the payload\nX") == some false
#guard accepts 250 (forward ++ "syntax 'a' '\\n' 'b' : fresh\na\nb") == some true

end PEG.Extension.Metacircular
