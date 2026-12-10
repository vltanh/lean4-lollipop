# Verification record

This record distinguishes source development from successful proof checking.
It is updated with observed results; workflow configuration alone does not
establish that a check passed.

## Environment

- Lean: `leanprover/lean4:v4.36.0`.
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- All transitive dependency revisions are committed in `lake-manifest.json`.
- GitHub Actions installs the pinned toolchain, obtains the matching Mathlib
  cache, builds the proof library and Palomar entry points, and runs the
  configured checks.

## Development checks observed

At development commit `5dcbbb53f7f0036bc41de931ec33e47eff824c30`,
[CI run 2](https://github.com/vltanh/lean4-lollipop/actions/runs/48431296799)
successfully compiled `Lollipop.IntegerFormula` and `Lollipop.Definitions`.
It found two elaboration issues in the other foundation modules: quotient
setoid inference and a coordinate case split. Both were repaired in the next
development revision. That failed run is not presented as whole-project
verification.

The complete graph proof, support restriction, geometric definitions,
Palomar statements and solution are under verification on the PR branch.
The graph-attainment construction and third selected theorem have also
been added; their compilation and verification are pending.
The new four-stem and five-circle obstruction sources, circle embedding,
and graph-score application to actual geometric families are likewise
awaiting compilation and verification.
No completed whole-project, Comparator, or independent-kernel result is
asserted by this development record yet.

## Static checks

- The metadata validates against the official v0.4 schema.
- The Challenge's shared definitions agree byte for byte with the Solution's.
- The Challenge imports Mathlib only and is below the Palomar size limits.
- The proof files contain no `sorry`, `admit`, custom `axiom`, `native_decide`,
  `unsafe`, `implemented_by`, or `extern` declarations. The deliberate
  Challenge statement holes are excluded from the solution import graph.
- These static checks are useful audits; they are not kernel verification.

## Formal scope

The selected claims are the graph upper bound, the exact four-cluster
maximum, and the exact graph maximum including attainment on every `Fin n`.
The full Euclidean connected-region proposition remains unproved in Lean.
See [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md). Neither Palomar registration
nor external mathematical refereeing has occurred.
