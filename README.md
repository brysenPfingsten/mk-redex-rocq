# miniKanren reduction semantics in Rocq

This repository formalizes a fine-grained miniKanren search machine and proves that its executable implementation finds exactly the solutions of an independent source-level semantics. 
The reduction semantics is the main specification: search trees record which disjunction branch is selected, where execution is delayed, and which conjunctions are waiting for an answer.
The extracted OCaml runner computes these same steps.

The language has equality by unification with an occurs check, conjunction, disjunction, fresh variables, and recursive relations.
Terms include symbols, strings, natural numbers, Booleans, the empty list, and pairs. 
Disequality, negation, cuts, and constraint stores beyond substitutions are not included.

## Main results

| Result | Statement and source |
| --- | --- |
| Determinism | `step_deterministic`: an expression has at most one next expression. [Operational/Determinism.v](src/Operational/Determinism.v) |
| Machine safety | `progress`, `step_ok`, and `multi_ok`: valid expressions are terminal or can step, and execution preserves the runtime invariant. [Operational/WellFormed.v](src/Operational/WellFormed.v) |
| Scheduling | `global_no_stranding`: a chosen delay occurrence is released after finitely many steps in a valid execution. [Operational/DelayFairness.v](src/Operational/DelayFairness.v) |
| Unification | `unification_correct` packages a unique specified outcome, exact failure detection, and a most general extension on success; `unify_fn_correct` establishes the same contract for execution. [Proof explanation](docs/proofs.md#a-single-solver-correctness-contract) |
| Search soundness | `search_soundness`: every ground assignment represented by an observed answer satisfies the original goal on the query variables. [Correctness/Soundness.v](src/Correctness/Soundness.v) |
| Search completeness | `source_search_completeness`: every source solution is represented by an answer in some finite execution prefix. [Correctness/Completeness.v](src/Correctness/Completeness.v) |
| Main equivalence | `source_solution_iff_reduction_answer`: source solutions are exactly the answers reachable by `multi`, with no axiom dependencies. [Correctness/Completeness.v](src/Correctness/Completeness.v) |
| Terminated search | `terminated_search_exhaustive`: every solution is represented in a final configuration; `terminated_search_finite_failure` rules out solutions when it has no answers. [Correctness/Completeness.v](src/Correctness/Completeness.v) |
| Executable correspondence | `next_step_spec`, `run_steps_exact`, and `multi_run_steps`: executable steps agree with reduction, and every finite reduction endpoint can be reproduced with enough fuel. [Execution](src/Execution) |
| Checked interface | Invalid source requests are rejected before execution; reports have certified completion status, traces, and substitution projection. [Execution/Interface.v](src/Execution/Interface.v) |

The `ok_*` validity judgments are defined together in [Language/WellFormed.v](src/Language/WellFormed.v); their opening and bound lemmas are in [Language/WellFormedProperties.v](src/Language/WellFormedProperties.v).

The main theorem, `source_solution_iff_reduction_answer`, says that a ground assignment on the original query variables satisfies the source goal if and only if some finite reduction observes an answer representing that assignment. `source_solution_iff_runner_answer` transfers this result to finite-fuel execution.
It assumes a closed relation environment, a correctly scoped source goal, and query IDs below the initial allocation counter.
The initial substitution is empty.
Search may be infinite: the theorem gives a finite prefix for each solution, not a bound for completing the entire search.
`run_query_correct` covers the paper's `run` convention: `∃(x̄) G` starts at counter 0, allocates IDs `0 … k−1`, and projects answers on those IDs.
When a run reports `complete`, `run_validated_complete_exhaustive` ensures that its final answers represent every solution.

Answers are symbolic substitutions and can represent infinitely many ground assignments.
Projection hides internal fresh variables.
The declarative semantics defines a set of ground solutions; it does not prescribe answer order or multiplicity.
Those are operational properties of the reduction semantics and its traces.

## Build and verify

The Nix flake pins Rocq, its standard library, and OCaml.
From a checkout with all source files tracked:

```sh
nix build
nix flake check -L
```

`nix build` installs the Rocq libraries and `result/bin/mk-search`.
Both commands build the proofs and executable, run independent `coqchk` auditing of every module registered in `_CoqProject`, and run the executable tests.
The flake excludes local compiled artifacts, so existing `.vo` or OCaml object files cannot bypass source compilation.
Checks run on the current platform; the flake declares Linux and Darwin on x86-64 and AArch64.

For interactive proof development or a local build:

```sh
nix develop
make -f Makefile.coq all
make -C extract check
```

The development shell generates `Makefile.coq`. Without Nix, provide Rocq,
the Rocq standard library, OCaml, and Make on `PATH`, then run:

```sh
coq_makefile -f _CoqProject -o Makefile.coq
make -f Makefile.coq all
make -C extract check
```

`make -C extract test` runs the executable tests without the additional `coqchk` pass.
The test suite includes basic execution checks, interface checks, relation checks, and CLI integration checks.

## Run a query

Build the local executable with `make -C extract all`, or use `result/bin/mk-search` after `nix build`.
This example asks for every split of the list `[1,2]`:

```sh
extract/mk-search --fuel 200 extract/examples/appendo-splits.sexp
```

```text
status: complete
steps: 48
answers: 3
answer 1: {q0 = nil; q1 = (1 . (2 . nil))}
answer 2: {q0 = (1 . nil); q1 = (2 . nil)}
answer 3: {q0 = (1 . (2 . nil)); q1 = nil}
```

`--fuel` limits reduction steps. 
`complete` means search reached a terminal state; `fuel exhausted` means work remains, and already observed answers are retained.
Exit codes are 0 for completion, 2 for invalid input, and 3 for exhausted fuel.
`--trace` prints the initial expression and each successor.
Fuel does not measure wall-clock time or the internal work of unification.

Programs are S-expressions containing relation definitions, an initial allocation counter, a list of query IDs, and a goal.
The interface validates scope, relation lookup, and call arity before constructing the initial state.
For example:

```lisp
(program
  (relations standard)
  (counter 1)
  (query 0)
  (goal (call 0 (cons (nat 1) nil) (cons (nat 2) nil) (var 0))))
```

The standard library assigns indices 0, 1, and 2 to `appendo`, `membero`, and `listo`.
It is defined in Rocq and extracted into the runner.
Explicit user relation definitions are supported as well.
See the [executable guide](extract/README.md) for the complete input grammar, status semantics, and OCaml interface, and the [example guide](extract/examples/README.md) for forward, backward, partial, and infinite queries with expected answers.

## Read the formalization

The source is organized by responsibility:

```text
src/Language/       syntax, substitution, scoping, relational unification
src/Operational/    reduction, invariants, determinism, delay scheduling
src/Declarative/   ground meaning, opening, valuations, finite derivations
src/Correctness/    unification models, search soundness and completeness
src/Execution/      executable functions, validation, reports and extraction API
src/Examples/       syntax tests, semantic examples and standard relations
extract/            extraction entry point, OCaml frontend, programs and tests
```

Start with `Language/Terms.v`, `Goals.v`, and `Trees.v`, then `Operational/Reduction.v`.
The [architecture guide](docs/architecture.md) explains the module boundaries and dependencies.
The [proof guide](docs/proofs.md) explains the major proofs in natural language, including their invariants, induction measures, and difficult cases.

### Reduction rules and constructors

The paper names the reduction rules, and [Operational/Reduction.v](src/Operational/Reduction.v) formalizes each one as a constructor of the head reduction relation `Head` (prefix `H_`) or of the step relation `step` (prefix `S_`).
A further constructor of `step`, `S_ctx`, closes `Head` under search contexts.

| Rule | Constructor | Rule | Constructor |
| --- | --- | --- | --- |
| DistrDisj | `H_disj` | PruneRight | `H_prune_right` |
| DistrConj | `H_conj` | SubstFresh | `H_fresh` |
| LeftAnsConj | `H_left_ans_conj` | Delay | `H_relcall` |
| RightAnsConj | `H_right_ans_conj` | Proceed | `H_proceed` |
| AssocRightLeft | `H_assoc_rl` | UnifySucc | `H_unify_ok` |
| AssocRightRight | `H_assoc_rr` | UnifyFail | `H_unify_fail` |
| AssocLeftLeft | `H_assoc_ll` | DelayConj | `H_delay_conj` |
| AssocLeftRight | `H_assoc_lr` | DelayLeft | `H_delay_left` |
| SuccConj | `H_succ_conj` | DelayRight | `H_delay_right` |
| PruneConj | `H_prune_conj` | InvokeDelay | `S_delay` |
| PruneLeft | `H_prune_left` | PromoteLeft | `S_promoteL` |
| | | PromoteRight | `S_promoteR` |

The paper's tree forms `go (r(t…) σ)`, `S₁ ← S₂`, and `S₁ → S₂` are the constructors `tproceed`, `tdisjL`, and `tdisjR`.

## Scope and trust

The source-level soundness and completeness theorems have no axiom dependencies.
Executable correctness uses the existing proof irrelevance and dependent functional extensionality assumptions needed by executable unification.
There are no admitted proofs or project-defined axioms.

The semantic validator, stepper, status classification, trace collection, and answer projection are extracted from Rocq.
The OCaml parser and printer are handwritten.
Extraction, the OCaml compiler, and the runtime remain part of the trusted path from formal functions to printed output.

Use `Frontend.run` or extracted `checked_run` for external source programs.
Low-level extracted functions have erased proof preconditions and are not input-validation boundaries.
Raw runtime checkpoint import is not exposed; requests construct their own empty initial substitution.

The project is distributed under the [MIT license](LICENSE).
