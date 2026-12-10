# Statement and proof fidelity

## The full Euclidean statement

The original question asks for the greatest number of connected components
of the complement of a finite family of circles with outward radial rays in
the real plane. `Palomar/Challenge.lean` defines this model directly using
arbitrary real centers, positive radii, and unit directions. A carrier is
the circle together with the radial ray whose parameter is at least the
radius, so the attachment point is included.

`EuclideanRegions A` is the ordinary Mathlib connected-component quotient
of the actual complementary subspace. `HasEuclideanRegionMaximum n k`
requires both:

- For every family `A : Fin n → EuclideanLollipop`, its region type is
  finite and its cardinality is at most `k`.
- There exists such a family with a finite region type of cardinality
  exactly `k`.

The selected geometric theorem is
`LollipopChallenge.regionFormula_isEuclideanMaximum`. It asserts this
maximum for every natural `n`, including `n = 0`, with

\[
R(n)=\left\lfloor\frac{97n^2}{32}\right\rfloor-n+1-\varepsilon(n),
\]

where `ε(n)` is one for residues `1, 2, 8, 14, 15` modulo `16`, and zero
otherwise. At `n = 0`, the empty arrangement has one complementary region.

No distinctness or general-position condition restricts the universal
clause. Coincident circles, overlapping stems, tangencies, shared attachment
points, and triple intersections are included. Explicit finiteness prevents
the convention `Nat.card` of an infinite type being zero from making the
upper-bound clause vacuous. The proposed formula is not used to define
the actual region count or the geometric optimum.

## The four selected statements

`Palomar/comparator.json` selects the following declarations.

| Challenge declaration | Mathematical content | Proof entry point |
|---|---|---|
| `LollipopChallenge.twoGraph_bound` | The unrestricted `K4`-free/`K5`-free bound on the two edge counts plus their common edge count | `Lollipop.twoGraph_bound` |
| `LollipopChallenge.graphBound_isGreatest` | Exact four-cluster integer optimization, with nonnegative attaining multiplicities for every `n` | `Lollipop.graphBound_isGreatest` |
| `LollipopChallenge.graphBound_isGreatest_graphs` | Exact graph maximum, with attaining graph pairs on every `Fin n` | `Lollipop.graphBound_isGreatest_graphs` |
| `LollipopChallenge.regionFormula_isEuclideanMaximum` | The unrestricted actual Euclidean region maximum, with finiteness and geometric attainment | `Lollipop.Geometry.hasRegionMaximum` |

The graph statements use ordinary Mathlib simple graphs and actual edge
counts. They assume no geometric realizability condition and impose no size
cutoff. The integer statement ranges over every nonnegative quartet whose
sum is `n`.

The Challenge imports Mathlib only. Its geometric and combinatorial
definitions are repeated in the Solution's shared definition block, and
the Solution imports the proof library without importing the Challenge.
The coordinate conversions in the geometric entry point preserve each
carrier and arrangement by the definitions themselves. The four deliberate
Challenge placeholders are statements of record, not proof dependencies.

## How the geometric premises are discharged

The full theorem is proved in `Lollipop/GeometrySolution.lean`.
Its final declarations `hasRegionMaximum` and `geometricClaim` have no
topological, crossing-count, or realizability hypotheses.

The unrestricted upper bound uses actual connected components of pair
intersections. `GeometryPairComponents` proves their finiteness and the
same `7/5/4` allowance even when an intersection has infinitely many points:
overlapping stems form a convex piece, and coincident circles form a
connected piece. `GeometryClosedCircleObstruction` includes external circle
tangency in the circle graph and proves its `K5` obstruction. The graph
bound therefore applies to arbitrary families.

The planar argument compactifies the rays at one common point by inversion
and proves the region change caused by inserting an actual lollipop.
`PlaneIntervalComponents` decomposes a compact arc intersection into its
actual ordered component intervals. `PlaneArcIntervalInsertion` bounds the
new regions by the gaps between them. `PlaneComponentGluing` and
`PlaneLollipopInsertion` combine the three arcs at their actual endpoints.
`GeometryRegionInduction` then sums the component allowances. No
region-preserving general-position reduction or Euler identity is assumed
in the unrestricted upper bound.

The lower bound constructs actual Euclidean arrangements. The modules
`GeometryClusterConstruction` and `GeometryAttainment` provide the four
clusters with exact pair-intersection counts and no triple carrier points.
For these finite intersections, `GeometryRegionCount` derives the exact
region count from the embedded arc network. The integer attaining quartet
then yields `Lollipop.Geometry.exists_arrangement_attaining_regionFormula`
for every natural input. The construction's position properties are proved
for its witnesses; they do not restrict the universal upper bound.

`Lollipop.Geometry.finite_regions` separately establishes finiteness of
the actual region type for every family using semialgebraicity. The final
maximum theorem supplies this evidence in both clauses.

## Verification status

**The complete geometric proof and all four Solution entry points passed
the full Lean build, the 1,436-declaration proof-library axiom audit, and
Comparator with `--paranoid`** at commit
[`2eee33f2fd181434b179223fc9eb0ce5d131d0d7`](https://github.com/vltanh/lean4-lollipop/commit/2eee33f2fd181434b179223fc9eb0ce5d131d0d7),
in [workflow run 48459643346](https://github.com/vltanh/lean4-lollipop/actions/runs/48459643346).
Lean default, Lean paranoid, Lean4Lean, NanoDa, con-leche, and con-ron
accepted the complete exported solution. Only `propext`, `Classical.choice`,
and `Quot.sound` were permitted. The exact checker results and source
fingerprints are recorded in [VERIFICATION.md](VERIFICATION.md).

Historically, commit
[`b50eefd60a34be748949fa3859489d24e291c538`](https://github.com/vltanh/lean4-lollipop/commit/b50eefd60a34be748949fa3859489d24e291c538)
passed the complete build for its then-current scope, a 416-declaration
`Lollipop` axiom audit, and Comparator for the three graph/arithmetic entry
points in
[workflow run 48439806128](https://github.com/vltanh/lean4-lollipop/actions/runs/48439806128).
Lean default, Lean paranoid, Lean4Lean, NanoDa, con-leche, and con-ron
accepted that exported solution, with only `propext`, `Classical.choice`,
and `Quot.sound` permitted. Those historical results do not verify the
subsequently added geometry and topology sources.

“Proof source written,” “Lean compiled,” “axioms audited,” “independent
kernel checked,” “Comparator passed,” and “Palomar registered” describe
different outcomes. Only checks observed for the relevant revision support
the corresponding claim. The source review in
[geometry-completion-review.md](../audit/geometry-completion-review.md)
is an internal mathematical and statement audit, not external refereeing
or formal verification.
