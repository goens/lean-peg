import PEG.Extension.Termination
import Lean.Elab.Term
import Lean.Data.NameMap

/-! The ANSI C recognizer from the extensible PEG case study. Each rule is an
expression of the certified calculus. A declarator synthesizes just its name.
The production `type_name_token` classifies visible typedefs. -/
namespace PEG.Extension.AnsiC

private abbrev ref : Nonterminal → Expr := Tree.call
local infixr:60 " ／ " => Tree.choice
local infixr:65 " ⬝ " => Tree.seq

private def opt (e : Expr) := e ／ .empty
private def ahead (e : Expr) : Expr := .neg (.neg e)
private def raw (s : String) := literal s.toList
private def lexeme (e : Expr) : Expr := .seq e (ref `s) .left
private def tok (s : String) := lexeme (raw s)
private def word (s : String) := raw s ⬝ ref `word_boundary
private def kw (s : String) := lexeme (word s)
private def alts : List Expr → Expr
  | [] => .neg .empty
  | [e] => e
  | e :: es => e ／ alts es
private def chars (s : String) := alts (s.toList.map Tree.term)
private def between (l : String) (e : Expr) (r : String) : Expr :=
  .seq (tok l) (.seq e (tok r) .left) .right
private def parens (e : Expr) := between "(" e ")"
private def withScope (e : Expr) : Expr := .scope [`type_name_token] e

private abbrev Rule := Nonterminal × Expr
private def star (n : Nonterminal) (item : Expr) : Rule :=
  (n, opt (item ⬝ ref n))
private def tailName (n : Nonterminal) := Lean.Name.str n "tail"
private def many1 (n : Nonterminal) (first more : Expr) : List Rule :=
  [(n, first ⬝ ref (tailName n)), star (tailName n) more]
private def commaList (n item : Nonterminal) :=
  many1 n (ref item) (tok "," ⬝ ref item)

private def letters := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
private def digits := "0123456789"
private def printable := String.ofList ((List.range 95).map (fun i => Char.ofNat (32+i)))
private def simpleTypes := ["void", "char", "short", "int", "long", "float", "double", "signed", "unsigned"]
private def storage := ["extern", "static", "auto", "register", "inline"]
private def qualifiers := ["const", "volatile"]
private def keywords := simpleTypes ++ storage ++ qualifiers ++
  ["typedef", "struct", "union", "enum", "sizeof", "if", "else", "switch", "while", "do", "for",
   "goto", "continue", "break", "return", "case", "default"]
private def keywordRules : List Rule :=
  (keywords ++ ["va_arg", "__builtin_va_arg", "__builtin_offsetof", "__builtin_va_list"]).map
    fun s => (Lean.Name.mkSimple s, word s)
private def words (ws : List String) := alts (ws.map kw)
private def name := lexeme (.capture (ref `ident))
private def valueName := .neg (ref `type_name_token) ⬝ name

-- A spelling can be a prefix of another typedef. Test its boundary inside
-- each new alternative, before the ordered choice can commit.
private def spelling : ResultTemplate := Tree.extra .spelling ⬝ .call `word_boundary
private def previous : ResultTemplate := .extra (.snapshot `type_name_token)
private def addType (e : Expr) := Expr.writeResult e `type_name_token (spelling ／ previous)
private def hideType (e : Expr) := Expr.writeResult e `type_name_token (.neg spelling ⬝ previous)

-- Most object names have never been typedefs. Avoid accumulating a negative
-- test in the type production for each such object in a translation unit.
private def hideVisible (test e : Expr) := Tree.seq (ahead test) (hideType e) .right ／ e
private def objectDeclarator := hideVisible (ref `typeAtHead) (ref `declarator)

private def lexical : List Rule := [
  (`dot, chars printable), (`dig, chars digits), (`hex, chars (digits ++ "abcdefABCDEF")),
  (`alph, chars letters), (`idContinue, chars (letters ++ digits ++ "_")),
  (`word_boundary, .neg (ref `idContinue)), star `idTail (ref `idContinue),
  (`ident, .neg (alts (keywords.map word)) ⬝ chars (letters ++ "_") ⬝ ref `idTail),
  (`space, chars " \t\r\n\x0b\x0c" ／ ((raw "//" ／ raw "#") ⬝ ref `lineText) ／
    (raw "/*" ⬝ ref `commentText ⬝ raw "*/")),
  star `lineText (ref `dot ／ chars "\t\x0b\x0c"),
  star `commentText (.neg (raw "*/") ⬝ (ref `dot ／ chars "\n\r\t\x0b\x0c")),
  star `s (ref `space),
  (`escape, chars "abefnrtv\\'\"?" ／ (raw "x" ⬝ ref `hex ⬝ ref `hexTail) ／
    (chars "01234567" ⬝ opt (chars "01234567" ⬝ opt (chars "01234567"))) ／ raw "\n"),
  star `hexTail (ref `hex), star `digitsTail (ref `dig),
  (`quotedEscape, raw "\\" ⬝ ref `escape),
  (`string, opt (raw "L") ⬝ raw "\"" ⬝ ref `stringText ⬝ raw "\""),
  star `stringText (ref `quotedEscape ／ (.neg (chars "\"\\") ⬝ (ref `dot ／ raw "\t"))),
  (`charItem, ref `quotedEscape ／ (.neg (chars "'\\") ⬝ (ref `dot ／ raw "\t"))),
  star `charTail (ref `charItem),
  (`character, opt (raw "L") ⬝ raw "'" ⬝ ref `charItem ⬝ ref `charTail ⬝ raw "'"),
  (`exponent, chars "Ee" ⬝ opt (chars "+-") ⬝ ref `dig ⬝ ref `digitsTail),
  (`intSuffix, opt (chars "uU" ⬝ opt (ref `longSuffix) ／ ref `longSuffix ⬝ opt (chars "uU"))),
  (`longSuffix, raw "ll" ／ raw "LL" ／ chars "lL"),
  (`num, ((raw "0" ⬝ chars "xX" ⬝ ref `hex ⬝ ref `hexTail ⬝ ref `intSuffix) ／
    (ref `dig ⬝ ref `digitsTail ⬝
      (((raw "." ⬝ ref `digitsTail ⬝ opt (ref `exponent)) ／ ref `exponent) ⬝ opt (chars "fFlL") ／
       ref `intSuffix)) ／
    (raw "." ⬝ ref `dig ⬝ ref `digitsTail ⬝ opt (ref `exponent) ⬝ opt (chars "fFlL"))) ⬝ ref `word_boundary),
  (`type_name_token, word "__builtin_va_list")
  ]

private def punctuators := ["++", "--", "->", "+=", "-=", "*=", "/=", "%=", "&=", "^=", "|=",
  "&&", "||", "==", "!=", "<=", ">=", "<<=", ">>=", "<<", ">>"]
private def op (s : String) :=
  let suffixes := (punctuators.filter (fun t => s != t && t.startsWith s)).map
    (fun t => raw (t.drop s.length).toString)
  lexeme (raw s ⬝ .neg (alts suffixes))
private def ops (ss : List String) := alts (ss.map op)
private def bin (n child : Nonterminal) (ss : List String) :=
  many1 n (ref child) (ops ss ⬝ ref child)

private def expressions : List Rule := [
  (`primary_expression, lexeme (ref `character) ／ (lexeme (ref `string) ⬝ ref `moreStrings) ／
    lexeme (ref `num) ／ valueName ／ parens (ref `compound_statement ／ ref `expression)),
  star `moreStrings (lexeme (ref `string)),
  (`builtinExpr,
    ((kw "__builtin_va_arg" ／ kw "va_arg") ⬝ parens (ref `assignment_expression ⬝ tok "," ⬝ ref `type_name)) ／
    (kw "__builtin_offsetof" ⬝ parens (ref `type_name ⬝ tok "," ⬝ ref `assignment_expression))),
  (`postfix_expression, (ref `builtinExpr ／ ref `primary_expression) ⬝ ref `postfixTail),
  star `postfixTail (between "[" (ref `expression) "]" ／ parens (opt (ref `argument_expression_list)) ／
    ((tok "." ／ tok "->") ⬝ name) ／ tok "++" ／ tok "--"),
  (`unary_operator, ops ["&", "*", "+", "-", "~", "!"]),
  (`unary_expression, ((tok "++" ／ tok "--") ⬝ ref `unary_expression) ／
    (kw "sizeof" ⬝ (parens (ref `type_name) ／ ref `unary_expression)) ／
    (ref `unary_operator ⬝ ref `cast_expression) ／ ref `postfix_expression),
  (`cast_expression, (parens (ref `type_name) ⬝ ref `cast_expression) ／ ref `unary_expression)
  ] ++ bin `multiplicative_expression `cast_expression ["*", "/", "%"] ++
  bin `additive_expression `multiplicative_expression ["+", "-"] ++
  bin `shift_expression `additive_expression ["<<", ">>"] ++
  bin `relational_expression `shift_expression ["<", ">", "<=", ">="] ++
  bin `equality_expression `relational_expression ["==", "!="] ++
  bin `and_expression `equality_expression ["&"] ++ bin `exclusive_or_expression `and_expression ["^"] ++
  bin `inclusive_or_expression `exclusive_or_expression ["|"] ++
  bin `logical_and_expression `inclusive_or_expression ["&&"] ++
  bin `logical_or_expression `logical_and_expression ["||"] ++ [
  (`conditional_expression, ref `logical_or_expression ⬝
    opt (tok "?" ⬝ ref `expression ⬝ tok ":" ⬝ ref `conditional_expression)),
  (`assignment_operator, ops ["=", "*=", "/=", "%=", "+=", "-=", "<<=", ">>=", "&=", "^=", "|="]),
  (`assignment_expression, (ref `conditional_expression ⬝ .neg (ref `assignment_operator)) ／
    (ref `unary_expression ⬝ ref `assignment_operator ⬝ ref `assignment_expression)),
  (`expression, ref `argument_expression_list), (`constant_expression, ref `conditional_expression)
  ] ++ commaList `argument_expression_list `assignment_expression

private def arraySuffix := between "[" (opt (ref `constant_expression)) "]"
private def params := parens (ref `parameter_type_list) ／ parens (ref `identifier_list) ／ parens .empty
private def suffix := arraySuffix ／ withScope params

-- In “int (*f(int T))(T x) { … }”, the return prototype sees the outer
-- typedef T, while the body sees the parameter T. Save the parameter
-- environment at the closing parenthesis and resume it at the body.
private def saveParams := Expr.write `bodyTypes (.snapshot `type_name_token)
private def resumeParams := Expr.write `type_name_token (.snapshot `bodyTypes)
private def definitionParams := withScope (params ⬝ saveParams)
private def direct (base rest : Expr) : Expr := .seq base rest .left
private def pointerThen (e : Expr) : Expr := .seq (opt (ref `pointer)) e .right

private def declarators : List Rule := [
  (`pointer, tok "*" ⬝ ref `qualifiers ⬝ opt (ref `pointer)),
  star `qualifiers (ref `type_qualifier),
  (`type_qualifier_list, ref `type_qualifier ⬝ ref `qualifiers),
  (`declarator, pointerThen (ref `direct_declarator)),
  (`direct_declarator, direct (name ／ parens (ref `declarator)) (ref `suffixes)),
  star `suffixes suffix,
  (`non_typedef_declarator, ref `declarator), (`non_typedef_direct_declarator, ref `direct_declarator),
  (`abstract_declarator, (ref `pointer ⬝ opt (ref `direct_abstract_declarator)) ／ ref `direct_abstract_declarator),
  (`direct_abstract_declarator, (parens (ref `abstract_declarator) ／ ref `abstractSuffix) ⬝ ref `abstractSuffixes),
  (`abstractSuffix, arraySuffix ／ withScope (parens (opt (ref `parameter_type_list)))),
  star `abstractSuffixes (ref `abstractSuffix),
  -- Locate the first function suffix on the declared name's spine.
  -- Nested callbacks use the ordinary declarator and cannot set bodyTypes.
  (`bodyTypes, .neg .empty),
  (`defDeclarator, pointerThen (ref `defDirect)),
  (`defDirect, direct (ref `headDirect) (definitionParams ⬝ ref `suffixes) ／
    direct (parens (ref `defDeclarator)) (ref `suffixes)),
  (`headDirect, direct (name ／ parens (pointerThen (ref `headDirect))) (ref `arraySuffixes)),
  star `arraySuffixes arraySuffix,
  (`typeAtHead, opt (ref `pointer) ⬝ (ref `type_name_token ／ (tok "(" ⬝ ref `typeAtHead))),
  (`oldParam, valueName),
  -- “int (T)” can be an abstract function declarator when T is a
  -- typedef. A pointer prefix alone must still leave “*p” to the named rule.
  (`parameter_declaration, ref `plainSpecs ⬝ opt (
    (ref `abstract_declarator ⬝ .neg (ref `ident ／ raw "(")) ／ objectDeclarator)),
  (`parameter_type_list, ref `parameter_list ⬝ opt (tok "," ⬝ tok "..."))
  ] ++ commaList `identifier_list `oldParam ++ commaList `parameter_list `parameter_declaration

-- After the first type specifier, a visible typedef spelling can start a
-- declarator (as in “T T”). Built-in specifiers and qualifiers still combine.
private def specs (n mods tail : Nonterminal) : List Rule := [
  (n, (ref mods ⬝ opt (ref n)) ／ (ref `type_specifier ⬝ ref tail)),
  star tail (ref mods ／ ref `fixedType)]

private def declarations : List Rule := [
  (`type_qualifier, words qualifiers), (`storage_class_specifier, words ("typedef" :: storage)),
  (`plainMod, ref `type_qualifier ／ words storage), (`anyMod, kw "typedef" ／ ref `plainMod),
  (`fixedType, words simpleTypes ／ ref `struct_or_union_specifier ／ ref `enum_specifier),
  -- The spelling splice is conservatively nullable. Re-read the identifier
  -- after lookahead to witness progress for the termination checker.
  (`type_specifier, ref `fixedType ／ (ahead (ref `type_name_token) ⬝ lexeme (ref `ident))),
  (`specifier_qualifier, ref `type_specifier ／ ref `type_qualifier),
  (`type_name, ref `specifier_qualifier_list ⬝ opt (ref `abstract_declarator)),
  (`struct_or_union, kw "struct" ／ kw "union"),
  (`struct_or_union_specifier, ref `struct_or_union ⬝
    ((name ⬝ opt (ref `memberBody)) ／ ref `memberBody)),
  (`memberBody, between "{" (ref `struct_declaration_list) "}"),
  (`struct_declaration, ref `specifier_qualifier_list ⬝ opt (ref `struct_declarator_list) ⬝ tok ";"),
  (`struct_declarator, (tok ":" ⬝ ref `constant_expression) ／
    (ref `declarator ⬝ opt (tok ":" ⬝ ref `constant_expression))),
  (`enum_specifier, kw "enum" ⬝ ((name ⬝ opt (ref `enumBody)) ／ ref `enumBody)),
  (`enumBody, between "{" (ref `enumerator_list ⬝ opt (tok ",")) "}"),
  (`enumerator, hideVisible (ref `type_name_token) (.seq name (opt (op "=" ⬝ ref `constant_expression)) .left)),
  (`initializer, between "{" (ref `initializer_list) "}" ／ ref `assignment_expression),
  (`initializer_list, ref `initializers ⬝ opt (tok ",")),
  (`init_declarator, objectDeclarator ⬝ opt (op "=" ⬝ ref `initializer)),
  (`typeInit, addType (ref `declarator) ⬝ opt (op "=" ⬝ ref `initializer)),
  (`declaration, ref `typedef_declaration ／ ref `other_declaration),
  (`typedef_declaration, ref `typedefSpecs ⬝ opt (ref `typeInits) ⬝ tok ";"),
  (`other_declaration, ref `plainSpecs ⬝ opt (ref `init_declarator_list) ⬝ tok ";"),
  (`typedefSpecs, (kw "typedef" ⬝ opt (ref `plainSpecs)) ／ (ref `plainMod ⬝ ref `typedefSpecs) ／
    (ref `type_specifier ⬝ ref `typedBeforeTypedef)),
  (`typedBeforeTypedef, (kw "typedef" ⬝ ref `plainTail) ／
    ((ref `plainMod ／ ref `fixedType) ⬝ ref `typedBeforeTypedef)),
  star `declaration_list (ref `declaration)
  ] ++ specs `declaration_specifiers `anyMod `anyTail ++ specs `plainSpecs `plainMod `plainTail ++
  specs `specifier_qualifier_list `type_qualifier `qualTypeTail ++
  many1 `struct_declaration_list (ref `struct_declaration) (ref `struct_declaration) ++
  commaList `struct_declarator_list `struct_declarator ++ commaList `enumerator_list `enumerator ++
  commaList `initializers `initializer ++ commaList `init_declarator_list `init_declarator ++
  commaList `typeInits `typeInit

private def functionDefinition : Expr :=
  let test := ref `typeAtHead
  -- The archived syntax also permits a plain declarator before a body.
  let head := ref `defDeclarator ／ direct (ref `declarator) saveParams
  let localName := hideVisible test (direct head resumeParams)
  let definition := direct localName (ref `declaration_list ⬝ ref `compound_statement)
  -- The name remains an ordinary identifier after the parameter scope ends.
  opt (ref `plainSpecs) ⬝ hideVisible test (.scope [`type_name_token, `bodyTypes] definition)

private def statements : List Rule := [
  (`expression_statement, opt (ref `expression) ⬝ tok ";"),
  (`selection_statement, (kw "if" ⬝ parens (ref `expression) ⬝ ref `statement ⬝ opt (kw "else" ⬝ ref `statement)) ／
    (kw "switch" ⬝ parens (ref `expression) ⬝ ref `statement)),
  (`iteration_statement, (kw "while" ⬝ parens (ref `expression) ⬝ ref `statement) ／
    (kw "do" ⬝ ref `statement ⬝ kw "while" ⬝ parens (ref `expression) ⬝ tok ";") ／
    (kw "for" ⬝ parens (ref `expression_statement ⬝ ref `expression_statement ⬝ opt (ref `expression)) ⬝ ref `statement)),
  (`jump_statement, ((kw "goto" ⬝ name) ／ kw "break" ／ kw "continue" ／
    (kw "return" ⬝ opt (ref `expression))) ⬝ tok ";"),
  (`labeled_statement, (kw "default" ／ (kw "case" ⬝ ref `constant_expression) ／ name) ⬝ tok ":" ⬝ ref `statement),
  (`compound_statement, withScope (between "{" (ref `declaration_list ⬝ ref `statement_list) "}")),
  (`statement, ref `jump_statement ／ ref `selection_statement ／ ref `iteration_statement ／
    ref `labeled_statement ／ ref `compound_statement ／ ref `expression_statement),
  star `statement_list (ref `statement),
  (`function_definition, functionDefinition),
  (`external_declaration, ref `declaration ／ ref `function_definition ／ tok ";"),
  (`translation_unit, ref `s ⬝ ref `external_declaration ⬝ ref `moreExternals),
  star `moreExternals (ref `external_declaration)
  ]

private def bodies := lexical ++ keywordRules ++ expressions ++ declarators ++ declarations ++ statements

-- Infer bounds at elaboration time. The kernel checks the resulting literal
-- signature against every body and every update template independently.
private def inferBounds : List (Nat × Bool) := Id.run do
  let mut table : Lean.NameMap Profile := {}
  for _ in [:bodies.length + 1] do
    let mut next := table
    let mut changed := false
    for (n, e) in bodies do
      let sig := fun k => (table.find? k).getD ⟨0, false⟩
      let p := exprProfile sig e
      let p := if n == `type_name_token || n == `bodyTypes then
        p.choice (profile sig (resultProfile sig) spelling)
      else p
      if table.find? n != some p then changed := true
      next := next.insert n p
    table := next
    if !changed then break
  return bodies.map fun (n, _) =>
    let p := (table.find? n).getD ⟨0, false⟩
    (p.rank, p.nullable)

private def bounds : List (Nat × Bool) := by_elab return Lean.toExpr inferBounds

def grammar : List Production := bodies.zipWith (fun (n, e) (rank, nullable) =>
    ⟨n, e, ⟨rank, nullable⟩⟩) bounds

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem certified : Production.check grammar = true := by decide +kernel

/-- Include surrounding trivia for fragment entry points. -/
def entry (n : Nonterminal) : Expr := .seq (ref `s) (lexeme (ref n)) .right

def recognize (n : Nonterminal) (input : String) : Result :=
  if grammar.any (fun d => d.name == n) then
    (Production.parseExpr grammar certified (entry n) input.toList rfl).val
  else .fail

def accepts (input : String) (start : Nonterminal := `translation_unit) : Bool :=
  match recognize start input with
  | .hit _ [] _ _ => true
  | _ => false

/-- Whole-input acceptance at a declared entry is equivalent to a complete
derivation in the original ePEG relation. -/
theorem accepts_iff (input : String) (start : Nonterminal)
    (known : grammar.any (fun d => d.name == start) = true) :
    accepts input start = true ↔ ∃ g v,
      Step (Production.rules grammar) (entry start) input.toList (.hit input.toList [] g v) := by
  let parsed := Production.parseExpr grammar certified (entry start) input.toList rfl
  have h := parsed.property
  unfold accepts recognize
  rw [ite_eq_left known]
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

end PEG.Extension.AnsiC
