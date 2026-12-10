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

$$
R(n)=\left\lfloor\frac{97n^2}{32}\right\rfloor-n+1-\varepsilon(n),
$$

where `ε(n)` is one for residues `1, 2, 8, 14, 15` modulo `16`, and zero
otherwise. At `n = 0`, the empty arrangement has one complementary region.

No distinctness or general-position condition restricts the universal
clause. Coincident circles, overlapping stems, tangencies, shared attachment
points, and triple intersections are included. Explicit finiteness prevents
the convention `Nat.card` of an infinite type being zero from making the
upper-bound clause vacuous.

## Statements selected by Comparator

`Palomar/comparator.json` selects the following declarations.

| Challenge declaration | Mathematical content | Proof entry point |
|---|---|---|
| `LollipopChallenge.twoGraph_bound` | The unrestricted `K4`-free/`K5`-free bound on the two edge counts plus their common edge count | `Lollipop.twoGraph_bound` |
| `LollipopChallenge.graphBound_isGreatest` | Exact four-cluster integer optimization, with nonnegative attaining multiplicities for every `n` | `Lollipop.graphBound_isGreatest` |
| `LollipopChallenge.graphBound_isGreatest_graphs` | Exact graph maximum, with attaining graph pairs on every `Fin n` | `Lollipop.graphBound_isGreatest_graphs` |
| `LollipopChallenge.regionFormula_isEuclideanMaximum` | The unrestricted actual Euclidean region maximum, with finiteness and geometric attainment | `Lollipop.Geometry.hasRegionMaximum` |
| `LollipopChallenge.rationalGenerator_correct` | Termination of the exact rational placement loop and optimality of every completed run with its prescribed sizes | `Lollipop.Generator.rational_generator_correct`, `Lollipop.Generator.RationalRun.correct` |

The graph statements use ordinary Mathlib simple graphs and actual edge
counts. They assume no geometric realizability condition and impose no size
cutoff. The integer statement ranges over every nonnegative quartet whose
sum is `n`.

Mahajan and Chopra's Theorem 1.1 uses the same quartet objective and
complementary region count. Their radial vector corresponds to `r • u`
for positive radius `r` and unit direction `u`. Their colored graph model
in Theorem 4.1 puts an edge in both graphs exactly when it has their common
edge color, whose contribution is three to `sigma`. Their ordered weight
counts each edge in both orientations. [Manuscript](https://github.com/Siddhartha-Mahajan/lollipop-problem-formalization/blob/f71d0c5c7de2d60ebdb929ec4d4152f55ff63b62/lollipop_formula_final_submission/manuscript/lollipop_formula.pdf) · [Formal model](https://github.com/Siddhartha-Mahajan/lollipop-problem-formalization/blob/f71d0c5c7de2d60ebdb929ec4d4152f55ff63b62/Lollipop/README.md)

The Challenge imports Mathlib only. Its Euclidean and graph definitions
come from the Solution's shared definition block. The generator definitions
come from `Lollipop/GeneratorDefs.lean`, which the Solution imports through
the proof library. Casting the rational coordinates to real coordinates
preserves each carrier in the geometric proof.

## The rational generator

The residue table gives the prescribed sizes for each input. The theorem
asserts that these sizes sum to the input size, expressed by a bijection
between the input indices and the cluster positions. For every order of
those positions, the denominator search has a completed run. Every
completed run has finitely many regions, has no point on three distinct
carriers, and reports the exact region maximum as a signed integer.

`RationalRun` describes the branch tests and denominator updates in
rational arithmetic. It indexes copies in reverse placement order.
The crossing test requires the prescribed circle, stem, and mixed
intersections between distinct clusters. An intersection record represents
`offset + multiplier * √radicand`; the records for an accepted pair
enumerate its actual intersection points. The clearance test rejects a
candidate whose carrier contains any of those points from the existing
arrangement.
`pairCache_push` shows that its intersection cache agrees up to permutation
with the incremental cache used by the C++ loop. The C++ implementation
uses GMP for its arithmetic and its runtime for parsing, allocation, and
serialization. [Generator guide](../cpp/README.md#correctness-in-lean)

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
