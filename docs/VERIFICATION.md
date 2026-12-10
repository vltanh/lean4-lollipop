# Verification record

The full geometric proof source is assembled and four declarations are now
selected by Comparator, including
`LollipopChallenge.regionFormula_isEuclideanMaximum`. Complete verification
of this expanded source is **in progress**. A successful older graph-only
run must not be read as verification of the new geometric theorem.

The historical successful evidence below covers exactly the three original
graph/arithmetic declarations. The current source and statement alignment
are described in [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md).

## Environment

- Lean: `leanprover/lean4:v4.36.0`.
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Current geometry dependency: TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`.
- Vendored PaperLib source: `4573418837ba257bb7b870b5536c64527b803642`; see `third_party/PaperLib-sources.json`.
- All transitive dependency revisions are committed in `lake-manifest.json`.
- GitHub Actions installs the pinned toolchain, obtains the matching Mathlib
  cache, builds the proof library and Palomar entry points, and runs the
  configured checks.

## Historical graph-only verified revision

Verified commit:
[`b50eefd60a34be748949fa3859489d24e291c538`](https://github.com/vltanh/lean4-lollipop/commit/b50eefd60a34be748949fa3859489d24e291c538).
The [successful workflow run](https://github.com/vltanh/lean4-lollipop/actions/runs/48439806128)
and its job `148788161531` record every gate passing.

The complete build command was:

```sh
lake build Lollipop Palomar.Solution Palomar.Challenge
```

This includes the unrestricted graph bound, exact arithmetic, attaining
graph pairs on every `Fin n`, ray-circle intersection lemmas, four-stem and
five-circle obstructions, and the obstruction-score bound for actual
Euclidean families. All three Palomar solution entry points compiled.
The Challenge's deliberate statement holes produced the expected warnings;
the Challenge is not imported by the proof library or Solution.

| Check | Observed result |
|---|---|
| Complete Lean build | Passed |
| Axiom audit v0.1.2 | Passed: 416 declarations under `Lollipop` lie within the permitted axiom list |
| Challenge/Solution Comparator | Passed for all three selected statements |
| Lean default kernel | Accepted the exported solution |
| Lean paranoid kernel | Accepted the exported solution |
| Lean4Lean | Accepted; reported 8,275 checked declarations |
| NanoDa | Accepted the exported solution |
| con-leche | Accepted; reported 8,274 declarations in verified mode |
| con-ron | Accepted; reported 8,274 declarations in verified mode |

The permitted axioms are exactly `propext`, `Classical.choice`, and
`Quot.sound`. The statement comparison and checker command was:

```sh
lake comparator --config Palomar/comparator.json --paranoid
```

The log explicitly exports these declarations from both Challenge and Solution:

- `LollipopChallenge.twoGraph_bound`
- `LollipopChallenge.graphBound_isGreatest`
- `LollipopChallenge.graphBound_isGreatest_graphs`

Thus the independent checks cover the unrestricted graph bound, the exact
integer optimization, and actual attaining graph pairs for every `n`.
The additional geometric lemmas were compiled and included in the library
axiom audit; they are not selected Comparator statements.

The historical structured result and source fingerprints are recorded in
[verification-results.json](../audit/verification-results.json). They identify
the older graph-only source exactly. The expanded geometric source and its
new fourth Comparator statement require fresh verification.

## Earlier development failure

The first complete build also passed at commit
`e43a5ff4bc307a9ef2bce8a14f916a7190295421` in
[the earlier run](https://github.com/vltanh/lean4-lollipop/actions/runs/48437104998).
An additional whole-library replay process then exited 139 after about
509 seconds; the runner also warned of only 46 MB free disk space. Its
cause was not established, and it was not counted as a successful check.
The successful workflow above frees unused SDK space, separates the gates,
and retains fresh Lean replay plus all bundled checks through Comparator.
It omits that additional whole-library replay.

## Static checks

- The metadata validates against the official v0.4 schema.
- The Challenge's shared definitions agree byte for byte with the Solution's.
- The Challenge imports Mathlib only and is below the Palomar size limits.
- The proof files contain no `sorry`, `admit`, custom `axiom`, `native_decide`,
  `unsafe`, `implemented_by`, or `extern` declarations. The deliberate
  Challenge statement holes are excluded from the solution import graph.
- These static checks are useful audits; they are not kernel verification.

## Current formal scope

The selected claims are the graph upper bound, exact four-cluster maximum,
exact graph maximum with attainment, and full Euclidean region maximum.
`Lollipop.Geometry.geometricClaim` assembles the latter from proved-source
geometric, topological, graph, arithmetic, and attainment arguments. The
full build, axiom audit, and four-statement Comparator result remain pending.
Neither Palomar registration nor external mathematical refereeing is claimed.
