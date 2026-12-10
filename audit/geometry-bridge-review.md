# Historical geometry-library search

**Historical checkpoint:** this note describes the earlier graph-only
revision `b50eefd60a34be748949fa3859489d24e291c538`. Subsequent work found and
used the genuine planar-drawing Euler theorem in `google-deepmind/formal-papers`
and the compatible TauCeti topology library. The complete geometric source
is now assembled; see [the current source review](geometry-completion-review.md)
and [verification record](../docs/verification.md). Statements below about
remaining work refer to that historical checkpoint.

Reviewed 9 December 2026. This note records a search for actual reusable Lean
results for the geometric part of the lollipop problem. It does not claim that
no such theorem could exist in any unsearched repository.

## A genuine reusable Jordan curve theorem

The Apache-2.0 repository [rkirov/jordan_pick](https://github.com/rkirov/jordan_pick)
contains a full continuous Jordan curve theorem. The actual source, not just the
README, was inspected:

- [JordanPick/JordanCurve.lean](https://github.com/rkirov/jordan_pick/blob/main/JordanPick/JordanCurve.lean)
- [JordanPick/JordanCurve/Arcs.lean](https://github.com/rkirov/jordan_pick/blob/main/JordanPick/JordanCurve/Arcs.lean)
- [JordanPick/JordanCurve/Counting.lean](https://github.com/rkirov/jordan_pick/blob/main/JordanPick/JordanCurve/Counting.lean)

The final theorem is `JordanCurve.jordan_curve`. For a continuous injective map
from the unit circle to `EuclideanSpace ℝ (Fin 2)`, it proves that the complement
has exactly two connected components, counted by `Nat.card`. It discharges the
intermediate Brouwer fixed-point interface using the repository's proved
`JordanCurve.Brouwer.brouwerFPT`.

Other potentially reusable results are:

| Declaration | Content |
| --- | --- |
| `JordanCurve.arc_not_separates` | The complement of a planar set homeomorphic to the closed unit interval is connected; the explicit Brouwer premise can be discharged by the preceding theorem. |
| `JordanCurve.component_boundary_eq` | Every complementary component of a Jordan curve has that curve as its frontier. |
| `JordanCurve.Arcs.sphere_split` | Two distinct points split the circle into two closed arcs homeomorphic to the unit interval. |
| `JordanCurve.Arcs.jordanCurve_split` | Transport of that split to a topological circle. |
| `JordanCurve.Counting.connectedComponents_subtype_eq_iff` | Connects equality in the `ConnectedComponents` quotient to equality of relative connected components. |

The inspected head is `7905cd4c75038b823a8204e5474996905dd50800`; its
[Lean Action CI](https://github.com/rkirov/jordan_pick/actions/runs/43547842140)
and [Comparator run](https://github.com/rkirov/jordan_pick/actions/runs/43547842153)
both report success. The Brouwer source was also inspected and its final theorem
has an actual proof. This is upstream evidence, not a rebuild in this project.

The inspected repository is pinned to Lean 4.35.0 and Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Reuse at this project's Lean 4.36.0
pin requires an actual port and rebuild. It has not been added as a dependency.
Its existence means that Jordan separation itself need not be developed from
scratch. It does not by itself supply the finite-arrangement region formula.

## Mathlib 4.36.0 inspection

The complete [Mathlib.lean import manifest](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib.lean)
was inspected, together with targeted code searches and these substantive files:

- [Geometry/Polygon/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Geometry/Polygon/Basic.lean)
  supplies polygon vertices, edges, boundary, nondegeneracy, and conversion to
  affine triangles; it does not supply complementary-face counting.
- [Combinatorics/SimpleGraph/Coloring/Vertex.lean](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean)
  still lists planar graphs under future work. Its graph embeddings and colorings
  are combinatorial objects, not planar topological embeddings.
- [Algebra/Homology/EulerCharacteristic.lean](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Algebra/Homology/EulerCharacteristic.lean)
  defines Euler characteristics of graded objects and homological complexes;
  these are not a theorem identifying faces of an embedded finite plane graph
  with components of its geometric complement.
- [Geometry/Manifold/Bordism.lean](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Geometry/Manifold/Bordism.lean)
  mentions transverse perturbations in explanatory prose. The inspected passage
  is not a proved generic-perturbation theorem for arrangements.

The search did not locate a ready-to-import theorem for either the required
embedded-graph face count or region-preserving generic perturbation of
circle–outward-ray arrangements in this Mathlib pin.

## Why the available combinatorial-map libraries are not the missing bridge

The inspected [mysticflounder/lean-formalizations combinatorial-map source](https://github.com/mysticflounder/lean-formalizations/blob/main/lean/LeanFormalizations/Combinatorics/CombinatorialMap/Basic.lean)
defines `CombinatorialMap.IsPlanar` by Euler characteristic equal to two. Its
Euler bounds and planar edge bounds are useful combinatorial statements, but
that definition does not establish that the faces correspond to components of
the complement of a given Euclidean drawing.

The same repository's [PlaneArcSeparation.lean](https://github.com/mysticflounder/lean-formalizations/blob/main/lean/LeanFormalizations/PachDeZeeuw/CrossingLemma/PlaneArcSeparation.lean)
contains a literal `sorry` in `exists_twoSidedPartition_of_arc`. Its assembled
`local_arc_separation` depends on that residual. The repository explicitly records
the drawing-to-genus-zero-map gap in [crossing-lemma-route-fork.md](https://github.com/mysticflounder/lean-formalizations/blob/main/docs/crossing-lemma-route-fork.md).
Neither result can be imported as an axiom-clean replacement for the missing
geometric bridge.

## Geometric formalization now compiled in this repository

At commit `b50eefd60a34be748949fa3859489d24e291c538`,
[workflow run 48439806128](https://github.com/vltanh/lean4-lollipop/actions/runs/48439806128)
passed the complete build and audited 416 declarations under `Lollipop`
against the allowlist `propext`, `Classical.choice`, and `Quot.sound`.
This includes the following geometry modules:

- `GeometryStatement` defines actual lollipops in the real plane, their union,
  complementary connected components, and the full `GeometricClaim`. That
  final proposition remains unproved. The module proves the ray--circle
  quadratic identity, the finite two-intersection bound, and the separation
  inequality forced by two outward hits.
- `GeometryStemObstruction` proves that the graph defined by negative scalar
  products of actual stem directions is `K4`-free.
- `GeometryObstructions`, `GeometryCircleVectors`, and
  `GeometryCircleObstruction` prove the five-vector obstruction, construct
  the normalized vectors of actual circles, and prove the resulting circle
  graph is `K5`-free.
- `GeometryGraphBound` applies the unrestricted graph theorem to these actual
  graphs for every finite family, without assumed clique-freeness.

Comparator with `--paranoid` also passed for the three selected
graph/arithmetic declarations. These geometry modules are outside that
export; their successful compilation and axiom audit are not a claim of
independent-kernel verification for them. The full geometric proposition
remains unproved.

## Concrete remaining work for a full geometric formalization

1. Prove the complete pair-crossing bound relating actual circle and ray
   intersections to the two geometric graph indicators. The compiled
   ray--circle lemmas and clique obstructions supply parts of this argument,
   but do not by themselves supply the full pair-count table.
2. Prove the generic-position reduction without decreasing the region count.
   Merely assuming that all tangencies, overlaps, and triple crossings are absent
   would restrict the original statement.
3. Construct the framed finite embedded graph and prove its face/component
   correspondence and Euler count, or prove an equivalent crosscut-insertion
   induction using the external Jordan theorem.
4. Verify a four-lollipop base arrangement, the local duplication operation,
   stability of all other transverse pair counts, and the induction producing
   arbitrary finite cluster multiplicities.

These are identifiable geometric obligations. The completed graph and arithmetic
modules do not assert them as definitions or silently include them among the
hypotheses of an alleged unconditional geometric theorem.
