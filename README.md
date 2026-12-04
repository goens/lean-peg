# PEG

A formalization of the paper ["Parsing expression grammars: a recognition-based syntactic foundation", by Brian Ford](https://dl.acm.org/doi/10.1145/964001.964011)

## Termination of single-target ePEGs

The core starts with the proposed single-target calculus. A write `μ(A ↦ u)` consumes nothing and installs `resolve Γ u` at `A`. Within a template, `γ(B)` copies the current production of `B`. An ordinary occurrence of `B` remains a live call. A successful `δ(e,A)` installs the exact matched literal in the grammar returned by `e`. Failure and lookahead restore the entry grammar. The relation is deterministic, including its output grammar. [Checked core](PEG/Extension/Core.lean) · [Core proposal, commit 933552d](https://github.com/opencompl/Extensible-PEG_PoC/blob/933552dd2f24eedb1b9b0256b794460abae763b9/EPEG/Core.lean#L160-L186)

### Why the paper's well-formedness rule fails

```text
A ← 'a'
B ← A
S ← μ(A ↦ γ(B)) ; A
```

Initially a call to either `A` or `B` reaches the literal. The paper's local mutation premise checks the replacement in this initial grammar. The update copies the syntax of `B`'s production, which is the live call `A`. The resulting production is `A ← A`. Any finite derivation for the next call would need a strictly smaller derivation of the same judgment. This holds for success and failure on every input. An even smaller witness drops `B` and writes the live call `A` directly. In the original batch notation this is `μ(ε, {A ↦ A}) ; A`, so the direct witness also avoids the printed WF table's ambiguity between ν and γ. [Checked witnesses](PEG/Extension/Examples.lean)

The historical Nitpick witness attacks a different step of the paper's proof. For `N ← !δ(ε,N)`, the abstract bind rule gives the *name* `N` possible empty success, while its snapshotted *body* can only fail. This falsifies equality of abstract outcomes across elimination. Even equality of the whole Hook relation across a parse is too strong. With `X ← 'x'` and a production containing `μ(ε,{X ↦ ε})`, Hook initially allows consuming success for `X`. After that write, the current body and the only possible replacement are both ε. [Recorded Nitpick model](https://github.com/goens/epeg_isabelle/blob/2ee16656ce7659386380c62b04184553b538070b/EPEG.thy#L309-L318)

The proposed Lean commit has no active Hook constructor for μ and no ePEG WF judgment. Its successful write always consumes zero. Its `bind_update_f` constructor also takes failure of the captured expression as its premise. The paper uses consuming success there, since a nonempty captured literal can subsequently fail to match. The counterexample above tests the paper's local WF rule applied to the corrected core.

### A sufficient static check

Each name declares a rank and whether its production may match empty. A live call from a production before consuming input must go to a strictly lower rank. Copying a body by γ inherits its rank bound, so a production can extend its own snapshot. Sequencing permits unrestricted ranks in its right operand when success of the left operand consumes input. The checker also verifies all writes in both operands. A capture that can be empty needs a target that allows empty matches. These constraints imply that every successful parse preserves the signature. The termination proof orders calls by remaining input length, then rank, then expression size. A finite list of annotated productions can be checked before parsing. The immutable PEG scaffold requires both sequence operands to have finite WF witnesses. Its induction alone would exclude guarded live recursion such as `R ← 'x'; R / ε`, which the new checker accepts. [Checker and soundness proof](PEG/Extension/Termination.lean)

The canonical Coq `Notation` port passes the checker, including the nullable pattern accumulator, the initially failing `Term`, and repeated extension of both. Repetition uses fresh right-recursive helpers or an immutable repetition production. The alphabet comes from the PoC where the canonical notes use ellipses. The theorem applies to this transcription. A smaller C `typedef` example checks capture, installation, and subsequent use. [Coq certificate](PEG/Extension/CoqNotation.lean) · [C-style example and rollback checks](PEG/Extension/Examples.lean)

### Returned spellings and scoped productions

A successful rule can return one spelling alongside the input it consumed. `capture(e)` returns the substring matched by `e`. Calls and ordered choice forward the result. A sequence can select the left or right result explicitly, with ordinary sequencing discarding both. For example, the declarator for `F(int x)` keeps the name from its left operand while checking the entire parameter list on the right. `writeResult(e, A, u)` parses `e` and installs the template at `A`, interpreting its spelling leaf as a quoted literal and its snapshots in the grammar returned by `e`. A missing result makes this update fail and roll back. An explicitly captured empty string is a valid result.

`scope[D](e)` runs `e` with the current productions. On success it restores the entry production of every name in `D` and preserves all other writes, the input consumed, and the returned spelling. Failure follows ordinary PEG rollback. Each nesting level restores its own entry state. Restoration preserves the signature because each selected production met the same bound at scope entry. [Operational rules](PEG/Extension/Core.lean) · [Preservation and certified parser](PEG/Extension/Termination.lean)

The constrained C grammar recognizes block bodies with declarations followed by nested blocks. It includes `int`, typedef names, ordinary declarations, named and unnamed parameters, pointers, and parenthesized declarators. Each completed declarator updates type-name recognition immediately, including before the next comma. Block and parameter scopes restore the outer bindings. The example uses ASCII identifiers, reserves the two keywords `int` and `typedef`, and omits initializers, general statements, and C type checking. [Grammar, certificate, and test cases](PEG/Extension/Typedef.lean)

Run `lake env lean PEG/Extension/Typedef.lean` to recheck the certificate and the positive and negative parser tests. For example, `Typedef.declaredName "(*Handler)(int argument)"` yields `some "Handler"`. The function `Typedef.accepts` checks whole block bodies, and `Typedef.accepts_iff` relates its answer to the operational semantics.

### Reflection and the metacircular parser

An input spelling can name a production. If `slot` contains the captured literal `atom`, the target of `μ(ν(slot) ↦ u)` is the production named `atom`. Inside a template, `ν(slot)` installs a live call to `atom`. Changing `slot` later leaves that call pointing at `atom`. Redefining `atom` changes what the call recognizes. A result-dependent write resolves both positions after its producer succeeds. Reflection accepts the canonical literal encoding of a nonempty spelling, interpreted as one flat Lean name. An empty or nonliteral slot makes the whole write fail with ordinary PEG rollback. [Operational rules](PEG/Extension/Core.lean) · [Examples and a divergent reflective write](PEG/Extension/Examples.lean)

The rank and nullability checker rejects either use of `ν`, even in an unused alternative. Its original certificates give termination in the full semantics. The theorem `conservative` proves that enabling reflection preserves and reflects every finite outcome on any ν-free grammar and expression, including the returned grammar and spelling. This holds even for grammars without a certificate. [Conservativity proof](PEG/Extension/Conservativity.lean) · [Termination proof](PEG/Extension/Termination.lean)

The metagrammar reads `declare_syntax_cat` and `syntax` declarations as input and uses the resulting start production on the remaining text. For example, this program accepts the final `y`. The start production gets its live call before either definition of `atom`.

```text
declare_syntax_cat atom
syntax atom : start_symbolξ
syntax 'x' : atom
syntax 'y' : atom
y
```

A fresh category starts with zero alternatives. Re-declaration preserves its current body. This matters for the archived C grammar, which declares and references `struct_or_union_specifier` without defining it. The metagrammar supports sequencing, ordered choice, grouping, negation, literals and repetition. Each starred RHS fragment supplies its own right-recursive helper name from its source text, including the final star, which category identifiers cannot contain. Ordinary scopes save the enclosing accumulators while compiling nested groups. The bounded evaluator returns a derivation for each completed success or failure and reports a separate cutoff when it runs out of depth. [Metagrammar](PEG/Extension/Metacircular.lean) · [Evaluator](PEG/Extension/Bounded.lean)

Run the original `C_in_Lean` example, including its 113 category declarations, 111 syntax definitions and embedded C function, with

```sh
lake build PEG.Extension.Metacircular
lake env lean --run tests/metacircular_archive.lean ../Extensible-PEG_PoC/EPEG/C-Lean.lean
```

### The ANSI C case study

The port includes all 105 named productions of the PoC’s scoped C grammar. A typedef updates `type_name_token` at the end of each declarator. For example, the second declarator of `typedef int T, (*F)(T *);` can already use `T`. An ordinary declaration that reuses a visible typedef name hides it before the initializer. Members, labels and tags retain their separate namespaces. [Grammar and termination certificate](PEG/Extension/AnsiC.lean)

Prototype parameters are local to the prototype. A function definition also needs the parameter bindings when its body starts. In `typedef int T; int (*f(int T))(T x) { return 0; }`, the second parameter list uses the outer typedef. Inside the body, `T` names the first parameter. The grammar snapshots the visible types at the end of the defining parameter list, restores the outer types for the rest of the declarator, and reinstates the snapshot for the body. Blocks restore their entry types on exit. [Scope and declarator tests](PEG/Extension/AnsiCTests.lean)

The certificate covers termination on every finite input. The theorem `AnsiC.accepts_iff` relates whole-input recognition to a derivation in the ePEG semantics. The language target is the archived recognizer for preprocessed C, including its SQLite built-ins, GNU statement expressions and permissive declaration specifiers. As in the original grammar, block declarations precede statements. The port skips preprocessor lines and checks syntax. It expects macro expansion upstream and leaves C type checking to a later stage. Equivalence to an ISO C specification remains unproved.

From this directory, parse a translation unit or a single production with

```sh
lake exe ansiC translation_unit ../Extensible-PEG_PoC/test/C/TranslUnit/translation_unit_Q.c
lake exe ansiC declarator ../Extensible-PEG_PoC/test/C/Declarator/declarator_1.c
```

Run the whole-input corpus regression over both archives, including their SQLite amalgamations and shells, with

```sh
python3 tests/ansi_c_corpus.py ../Extensible-PEG_PoC/test/C ../C-parsing-for-Lean4/Tests
```

### Relating the core to the original batch-update rules

- Both the cited Lean commit and the Isabelle `Mod` rule use a free template `e` where the conclusion names `u`. This permits the same write to produce different grammars. The core resolves the actual argument `u`.
- The checked semantics reads snapshots in the grammar at the write. Translating a guarded singleton update as `e ; μ(A ↦ u)` therefore sees successful changes made by `e`. This follows the appendix and the PoC interpreter. The original Mod rule consults the pre-guard grammar, and its printed Bind rule also discards other changes made by its operand.
- The original Mod rule resolves a simultaneous batch against one grammar. For example, with `A ← 'a'`, a batch `{A ↦ 'b', B ↦ γ(A)}` installs `'a'` at `B`. Two core writes in that order install `'b'`. Translating batches requires preserving their common snapshot. The revised Figure 3 gives the single-target rules, including reflective targets.

Run `lake build` here to check the proofs and examples. Run `lake exe peg` to execute the certificate check for the Coq grammar.
