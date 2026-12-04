import PEG.Extension.AnsiC

namespace PEG.Extension.AnsiC

-- A missing production denotes ε in the calculus. Catch accidental missing
-- references (including in update templates) independently of termination.
private def defined (n : Nonterminal) := grammar.any (fun d => d.name == n)

private def linked (leaf : α → Bool) (action : β → Bool) : Tree α β → Bool
  | .call n => defined n
  | .seq l r _ | .choice l r => linked leaf action l && linked leaf action r
  | .bind e n => defined n && linked leaf action e
  | .scope ns e => ns.all defined && linked leaf action e
  | .neg e | .capture e => linked leaf action e
  | .extra a => leaf a
  | .onResult e a => linked leaf action e && action a
  | .empty | .term _ => true

#guard (grammar.map Production.name).Nodup
#guard grammar.all fun d => linked (Update.check (fun n t => defined n && linked defined Empty.elim t))
  (Update.check (fun n t => defined n && linked (fun | .spelling => true | .snapshot k => defined k) Empty.elim t)) d.body

-- The full declarator, including its arguments, returns the declared spelling.
#guard (match recognize `declarator " (*Handler)(int (*callback)(int arg)) " with
  | .hit _ [] _ (some v) => String.ofList v == "Handler"
  | _ => false)
#guard accepts "typedef int T, (*F)(T *); F fp; T t;"
#guard accepts "int typedef T; const T typedef U; U u;"
#guard accepts "typedef int Tall, T; Tall x; T y;"
#guard !accepts "typedef int T; TT y;"
#guard !accepts "typedef int F(int arg); arg escaped;"

-- A new object hides the typedef before its own initializer and the next
-- declarator. Leaving one block restores exactly its entry bindings.
#guard accepts "typedef int T; int f(void) { int T = T + 1, x = T; return x; } T t;"
#guard !accepts "typedef int T; int f(void) { int T; T x; }"
#guard accepts "typedef int T; int f(void) { int T[sizeof(T *)]; return T[0]; }"
#guard accepts "typedef int T; int f(void) { { int T; { typedef char T; T x; } T = 1; } { T y; } }"
#guard !accepts "int f(void) { { typedef int U; U u; } { U escaped; } }"

-- A prototype restores its parameters. A definition keeps its own parameters
-- through the body, while a function type nested in that declarator restores.
#guard accepts "typedef int T; int f(int T); T global;"
#guard !accepts "typedef int T; int f(int T, T next);"
#guard accepts "typedef int T; int f(int T) { return T; } T global;"
#guard !accepts "typedef int T; int f(int T) { T hidden; }"
#guard accepts "typedef int T; int (f)(int T) { return T; } T global;"
#guard accepts "typedef int T; int (*f(int T))(int x) { return T; } T global;"
#guard !accepts "typedef int T; int (*f(int T))(int x) { T hidden; }"
#guard accepts "typedef int T; int f(int (*g)(int T), T x) { T local; return x; }"
#guard accepts "typedef int T; int (*f(void))(int T) { T local; }"
#guard accepts "typedef int T; int (*f(int T))(T x) { return T; }"
#guard !accepts "typedef int T; int (*f(int T))(T x) { T local; }"
#guard accepts "typedef int T; int (*f(int T))[sizeof(T *)] { return T; }"
#guard accepts "typedef int T; void f(int (T), T x) { T local; }"
#guard !accepts "typedef int T; void f(int (T)) { return T + 1; }"

-- Tags, members and labels use separate namespaces. Enum constants use the
-- ordinary identifier namespace and can shadow an outer typedef.
#guard accepts "typedef int T; struct T { T T; }; T f(struct T v) { T: return v.T; }"
#guard accepts "typedef int T; int f(void) { enum E { T = 1, U = T }; return U; } T x;"
#guard !accepts "typedef int T; int f(void) { enum E { T }; T x; }"
#guard accepts "typedef int T; int f(void) { return sizeof(T) + (T)1; }"
#guard !accepts "typedef int T; int f(void) { return T + 1; }"
#guard accepts "typedef int F; int F(void) { return F(); } int g(void) { return F(); }"
#guard !accepts "typedef int F; int F(void) { return 0; } F x;"
#guard !accepts "int f(void) { f(); int x; }"
#guard !accepts "int x; /* unfinished"
#guard !accepts "int x; @"
#guard !accepts "" `misspelled_rule

end PEG.Extension.AnsiC
