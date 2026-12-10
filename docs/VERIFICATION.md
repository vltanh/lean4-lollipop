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

## Complete Lean build observed

The entire project compiled successfully at commit
[`e43a5ff4bc307a9ef2bce8a14f916a7190295421`](https://github.com/vltanh/lean4-lollipop/commit/e43a5ff4bc307a9ef2bce8a14f916a7190295421)
in [CI run 48437104998](https://github.com/vltanh/lean4-lollipop/actions/runs/48437104998).
The successful command was:

```sh
lake build Lollipop Palomar.Solution Palomar.Challenge
```

This includes the unrestricted graph bound, exact arithmetic, attaining
graph pairs on every `Fin n`, ray-circle intersection lemmas, four-stem and
five-circle obstructions, and the obstruction-score bound for actual
Euclidean families. All three Palomar solution entry points compiled.
The Challenge's deliberate statement holes produced the expected warnings;
the Challenge is not imported by the proof library or Solution.

| Check in that run | Observed result |
|---|---|
| Complete Lean build | Passed |
| Additional whole-library `leanchecker` replay | Exited 139 after about 509 seconds; the runner also warned that only 46 MB of disk space remained |
| Axiom audit | Skipped after that process failure |
| Comparator and independent kernels | Skipped after that process failure |

The replay failure is not reported as a successful check or as a mathematical
proof rejection. Its cause has not been established. The next workflow
separates compilation from the axiom audit, frees unused SDK space on the
disposable runner, and runs the required Comparator with `--paranoid`.
That command retains fresh Lean-kernel replay and the independent checkers
for all selected claims. The additional whole-library replay is omitted.

No successful axiom-audit, Comparator, or independent-kernel result is
asserted by this record yet.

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
