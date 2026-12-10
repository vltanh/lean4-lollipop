# Palomar files

| File | Purpose |
| --- | --- |
| [Palomar/Challenge.lean](../Palomar/Challenge.lean) | Standalone statements in Mathlib's vocabulary |
| [Palomar/Solution.lean](../Palomar/Solution.lean) | Matching statements proved from the proof library |
| [Palomar/comparator.json](../Palomar/comparator.json) | Compared declarations and permitted axioms |
| [Palomar/formalization.yaml](../Palomar/formalization.yaml) | Project, literature, and statement metadata |

The primary result is `LollipopChallenge.regionFormula_isEuclideanMaximum`.
It states finiteness and the universal region bound for actual Euclidean
carriers, with geometric attainment for every natural family size. The
graph and integer results give the upper bound and the attaining cluster
sizes. [Statement alignment](STATEMENT_FIDELITY.md) · [Manuscript](paper/main.pdf)

`LollipopChallenge.rationalGenerator_correct` states termination and
correctness of the generator's exact rational placement loop. Its
completed runs attain the same region maximum with no triple carrier
points. [C++ generator guide](../cpp/README.md#correctness-in-lean)

From the repository root, run the build and local verification in the
[verification guide](verification.md). The pinned toolchain's built-in
Comparator uses `bubblewrap` on Linux.

```sh
lake comparator --config Palomar/comparator.json --paranoid
```

The selected axioms are `propext`, `Classical.choice`, and `Quot.sound`.
The independent Challenge imports Mathlib alone and contains theorem
placeholders. The Solution imports the proof library and defines its
statement vocabulary directly.

The on-demand preflight workflow selects the Comparator configuration and
metadata from `Palomar/`. [Palomar preflight](../.github/workflows/palomar_preflight.yml)
