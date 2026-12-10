# Verification record

The **complete unrestricted Euclidean region theorem passed every verification
gate**: the full Lean build, the proof-library axiom audit, the four-statement
Comparator, and all six configured kernel-checking modes. The completed log
ends with `Your solution is okay!`.

## Full geometric revision

Proof commit:
[`2eee33f2fd181434b179223fc9eb0ce5d131d0d7`](https://github.com/vltanh/lean4-lollipop/commit/2eee33f2fd181434b179223fc9eb0ce5d131d0d7).
Verification workflow:
[run 48459643346](https://github.com/vltanh/lean4-lollipop/actions/runs/48459643346),
job `148856478303`.

The checked theorem `Lollipop.Geometry.hasRegionMaximum` proves, for every
natural `n`, that every family of `n` Euclidean lollipops has finitely many
complementary connected components, bounded by `regionFormula n`, and that an
actual family attains that number. The upper bound has no general-position,
distinctness, or finite-intersection assumption. It includes coincident circles,
overlapping rays, tangencies, triple intersections, and `n = 0`.

All geometric and topological bridges are included: pair-intersection component
bounds, compactification, finite-overlap arc insertion, unrestricted induction,
actual planar-drawing Euler counts, and the all-size four-cluster construction.
The entry point in `Palomar/Solution.lean` repeats the independent Challenge's
ordinary Euclidean definitions and proves the same statement.

| Check | Observed result |
|---|---|
| Complete Lean build | Passed |
| Axiom audit v0.1.2 | Passed: 1,436 declarations under `Lollipop`, all within the permitted axiom list |
| Challenge/Solution Comparator, all four statements | Passed |
| Lean default kernel | Accepted the exported solution |
| Lean paranoid kernel | Accepted the exported solution |
| Lean4Lean | Accepted; reported 86,720 checked declarations |
| NanoDa | Accepted the exported solution |
| con-leche | Accepted; reported 86,719 declarations in verified mode |
| con-ron | Accepted; reported 86,719 declarations in verified mode |

The permitted axioms are exactly `propext`, `Classical.choice`, and
`Quot.sound`. The four selected declarations are:

- `LollipopChallenge.twoGraph_bound`
- `LollipopChallenge.graphBound_isGreatest`
- `LollipopChallenge.graphBound_isGreatest_graphs`
- `LollipopChallenge.regionFormula_isEuclideanMaximum`

The log explicitly exports all four declarations from both Challenge and
Solution. The kernel checks cover the selected solutions and their exported
dependency closure. The structured results, log digest, and SHA-256 fingerprints
of all 74 Lean files and seven configuration or provenance files are recorded in
[verification-results.json](../audit/verification-results.json). Subsequent
documentation updates preserve these checked source fingerprints.

## Reproduction and environment

- Lean: `leanprover/lean4:v4.36.0`.
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- TauCeti: `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`.
- Exact vendored PaperLib source: `4573418837ba257bb7b870b5536c64527b803642`;
  see [the provenance record](../third_party/PaperLib-sources.json).
- All transitive dependency revisions are committed in `lake-manifest.json`.
- Checker build references are recorded in
  [toolchain-checkers.json](../audit/toolchain-checkers.json).

From a clean checkout with the pinned Lean toolchain:

```sh
export LAKE_CONFIG=.github/lake-cache.toml
lake exe cache get
lake cache get --package=TauCeti --repo=TauCetiProject/TauCeti --rev=d91980bdc255e6e50506be147ad9bcb88eb9fcc0 --service=tauceti-public --mappings-only
lake build Lollipop Palomar.Solution Palomar.Challenge
lake comparator --config Palomar/comparator.json --paranoid
```

Comparator requires `bubblewrap` on Linux. The pinned GitHub Actions workflow
also runs axiom-audit v0.1.2 at revision
`46024e005996495c65ef609368e11ab39c4222e3` with root `Lollipop` and the three
permitted axioms above. Dependency caches accelerate retrieval and compilation;
the mathematical solution does not depend on an external certificate generator
or an external computation script.

The Challenge has four deliberate statement holes. It is compiled separately
and is never imported by the proof library or Solution. Their expected warnings
are not holes in the solution proof.

## Static checks

- All 74 Lean files use the module system and are within the 10,000-line
  per-file limit; the largest contains 1,344 lines.
- The Challenge imports Mathlib only and contains 113 lines / 4,535 bytes.
- Its shared definitions agree byte for byte with the Solution's.
- The solution source contains no `sorry`, `admit`, custom `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, `extern`, or `skipKernelTC`.
- The metadata validates against the pinned official v0.4 schema.
- All seven vendored PaperLib modules match their recorded upstream Git blobs.

These static checks supplement the actual build, axiom audit, and kernel checks.

## Historical graph-only verification

Commit
[`b50eefd60a34be748949fa3859489d24e291c538`](https://github.com/vltanh/lean4-lollipop/commit/b50eefd60a34be748949fa3859489d24e291c538)
passed [workflow 48439806128](https://github.com/vltanh/lean4-lollipop/actions/runs/48439806128),
job `148788161531`. That earlier run built the graph development, audited 416
declarations, and accepted its three selected graph/arithmetic statements with
all configured kernels. Lean4Lean reported 8,275 declarations; con-leche and
con-ron each reported 8,274 in verified mode.

The exact historical result and fingerprints are preserved in
[verification-graph-baseline.json](../audit/verification-graph-baseline.json).
That record does not certify the later geometric theorem.

An earlier extra whole-library replay at commit
`e43a5ff4bc307a9ef2bce8a14f916a7190295421` exited 139 after its build had passed;
the runner also reported very low free disk space. Its cause was not established
and it was not counted as successful verification. The current workflow frees
unused SDK space and retains statement-specific replay through Comparator and
all its configured kernels.

Palomar registration and human referee approval are separate from these
machine checks and are not claimed here.
