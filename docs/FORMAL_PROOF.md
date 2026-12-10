# The complete formal proof

The Lean development proves the unrestricted Euclidean region maximum for
every natural `n`, together with the two-graph bound, exact integer maximum,
and exact graph maximum. The full build, 1,436-declaration proof-library
axiom audit, and four-statement Comparator with `--paranoid` passed
at commit `2eee33f2fd181434b179223fc9eb0ce5d131d0d7` in
[workflow run 48459643346](https://github.com/vltanh/lean4-lollipop/actions/runs/48459643346).
Lean default, Lean paranoid, Lean4Lean, NanoDa, con-leche, and con-ron
accepted the exported solution. [VERIFICATION.md](VERIFICATION.md) records
the exact scope and checker results. The proof has the following parts.

In the graph argument, `D` is `K4`-free and `E` is `K5`-free on a common
finite vertex set. Write `B(n)` for `graphBound n`, the exact four-cluster
integer maximum evaluated below.

## 1. Integer optimization on fixed graphs

For the original fixed graphs (D,E), give each vertex a nonnegative integer
weight (m_i), with total (n). The matrix has weights (0,1,3) according
as a pair is in neither graph, exactly one, or both. Its diagonal is zero.
The formal objective is doubled:

\[
\mathcal E(m)=\sum_{i,j}W_{ij}m_im_j.
\]

Every coordinate lies between zero and (n), so a finite maximum exists.
Choose one with the smallest positive support. Restricting to that support
does not change the objective or mass; extension by zero transfers its
optimality back to the original vertex set.

For a direction with coordinates in ({-1,0,1}) and total zero, both
ends of the feasible interval are integers. If its quadratic coefficient is
nonnegative, one endpoint preserves or increases the objective and removes
a support vertex. This contradicts the choice of optimizer.

Consequently the graph union is complete on the support, and the
intersection has neither an induced four-vertex path nor two induced
disjoint edges. The local neighborhood and one-unit-transfer argument in
[PROOF.md](PROOF.md) forces the intersection to be complete multipartite.

## 2. The triangle-free branch as a square identity

A triangle-free complete multipartite graph has at most two parts. Give
their vertices signs (s_i=1) and (s_i=-1). On the support,

\[
W_{ij}=2-s_is_j-\mathbf1_{i=j}.
\]

Summing gives the exact identity

\[
\mathcal E(m)
=2\left(\sum_i m_i\right)^2
-\left(\sum_i s_im_i\right)^2
-\sum_i m_i^2.
\]

Since positive integer weights satisfy (m_i^2\ge m_i),

\[
\mathcal E(m)\le2n^2-n\le2(n^2-1)\le2B(n)
\quad(n\ge2).
\]

This is the signed-square proof in `BipartiteBound.lean`. It also covers a
single nonempty part. The smallest supports are handled directly.

If the intersection contains a triangle, a within-part edge of (D)
would make a four-clique together with two other parts. Completeness of
the union therefore makes (E) complete. Its five-clique exclusion leaves
at most four support vertices, which reduce to the four-cluster objective.

## 3. The exact arithmetic maximum

For (n=a+b+c+d), let

\[
Q=ab+3(ac+ad+bc+bd+cd).
\]

`IntegerFormula.lean` uses the identity

\[
33n^2=32Q+
\bigl(5(a+b)-3(c+d)\bigr)^2
+8(a-b)^2+24(c-d)^2.
\]

Nonnegativity of the three squares gives the continuous upper bound.
Residue arithmetic rules out the top integer in exactly the five
exceptional classes. Sixteen explicit nonnegative quartets attain the
result. For (n=16k+r), translating the quartet for (r) by
((3k,3k,5k,5k)) adds (264k^2+33kr) to its objective. Thus the
attainment argument covers every (n), rather than a checked cutoff.

The last graph step identifies the doubled adjacency-indicator sum with
twice the ordinary edge count, giving the statement in
`Palomar/Challenge.lean`.

## 4. Attaining graph pairs

`GraphAttainment.lean` turns any nonnegative quartet into ordinary graphs.
The vertices are pairs consisting of a cluster index and a position within
that cluster. The right graph joins every pair in different clusters. The
left graph merges the first two clusters, giving a three-partite graph.
Consequently the two graphs are respectively `K5`-free and `K4`-free.
Their combined edge score is exactly the four-cluster polynomial.

The explicit arithmetic maximizing quartet has total size `n`. Relabeling
the construction by a finite equivalence produces graphs on `Fin n` with
score `graphBound n`. Combining this with the unrestricted upper bound gives
`graphBound_isGreatest_graphs`. Empty clusters and `n = 0` are included.

## 5. The actual geometric obstruction graphs

For arbitrary Euclidean lollipops, stem adjacency means that the two unit
directions have negative scalar product. The circle graph used for the
unrestricted upper bound has adjacency

\[
r_i^2+r_j^2<d_{ij}^2\le(r_i+r_j)^2.
\]

The weak external inequality includes tangency. A positive-definite plane
argument excludes four pairwise negative direction products. Each circle
is also represented by a vector in a four-dimensional bilinear space with
a positive linear functional. The five-vector obstruction, including its
closed external boundary case, excludes a circle-graph five-clique.

`Lollipop.Geometry.geometric_closed_obstruction_score_le` in
`GeometryClosedCircleObstruction.lean` applies the graph bound to these graphs
for every lollipop family. The earlier strict circle graph and
its obstruction theorem remain available as intermediate results.

## 6. Pair intersections, including infinite overlaps

Let `c(A,B)` count the actual connected components of the intersection of
two carriers. `GeometryPairComponents` proves that this type is finite and

\[
c(A,B)\le4+\mathbf1_D+\mathbf1_E+\mathbf1_{D\cap E}.
\]

Thus the allowances are seven when both graph conditions hold, five when
exactly one holds, and four when neither holds. The proof starts with
actual quadratic circle and ray intersections. Two strict outward
ray-circle hits force the squared center distance above the sum of squared
radii; distance and scalar-product arguments exclude the remaining
patterns that would exceed the refined allowance.

For noncoincident circles, the carrier intersection is covered by at most two
circle-circle points, at most two points from each open-stem/circle
intersection, and the convex common part of the two open stems. Open stems
exclude their anchors, which are already in the circles. Coincident circles
instead contribute one connected circle, together with at most one convex
stem-overlap piece. A proved finite-cover lemma converts these covers to
bounds on the genuine connected-component quotient. No finiteness of the
point intersection is assumed.

Summing the pair allowances and applying the graph theorem gives

\[
\sum_{i<j}c(A_i,A_j)\le4\binom n2+B(n).
\]

## 7. Counting the actual complementary regions

`GeometryFiniteness` proves that the complement of every arrangement has
finitely many connected components, using semialgebraicity. The upper bound
then treats overlaps directly. Choose a point outside the arrangement and
invert about it. Adding the one common point at infinity makes every
carrier compact. The formal region equivalence uses that removing a point
from an open planar component does not disconnect it.

For an injective compact arc meeting an old compact set in `m` connected
components, `PlaneIntervalComponents` represents the parameter preimage
by exactly `m` ordered disjoint closed intervals. The initial and final
free tails create no region. Each intervening gap is a crosscut and creates
at most one region. `PlaneArcIntervalInsertion` proves the resulting
increase of at most `max(m-1,0)`.

A compactified lollipop consists of its tail and two semicircles.
`PlaneComponentGluing` proves the component-count inequality needed to
combine their shared endpoints. `GeometryArcIntersectionFiniteness`
discharges the insertion premises even for coincident circles and
overlapping stems. The common infinity point is counted once for the
entire overlap with the old arrangement. Induction yields

\[
\#\operatorname{Regions}(A)\le n+1+\sum_{i<j}c(A_i,A_j).
\]

`GeometryUpperBound` combines this with the pair sum and the exact identity
`n + 1 + 4 * n.choose 2 + graphBound n = regionFormula n`. This is an
unrestricted upper bound on actual complementary connected components.

## 8. Actual geometric attainment

The lower proof starts from four explicit rational lollipops with five
intersections for one designated pair and seven for every other pair.
Within each cluster, fix `P = c + (r/2)u` and use copies of radius `r` with
center `P - (r/2)v` and nearby unit direction `v`. Distinct copies have
exactly four intersections. Strict inequalities preserve the five/seven
cross-cluster counts in a common parameter neighborhood.

Each fixed point belongs to only finitely many members of a parameter
family. Inductive avoidance of finitely many forbidden parameters therefore
produces any requested finite cluster sizes with no triple carrier points.
The arithmetic maximizing quartet supplies a total of
`4 * n.choose 2 + graphBound n` actual pair intersections. The exact base,
pivot identities, and avoidance proof are detailed in
[GEOMETRIC_CONSTRUCTION.md](GEOMETRIC_CONSTRUCTION.md).

For finite pair intersections, the compactified arcs are subdivided into
an actual embedded network. The vendored PaperLib planar-drawing Euler
theorem gives

\[
\#\operatorname{Regions}(A)=n+1+\sum_p(k(p)-1),
\]

where `k(p)` counts the carriers through an ordinary vertex. With no triple
points, this sum is the total number of pair intersections. Subdivision
vertices on only one carrier contribute zero. The identity permits
tangencies and shared anchors; it is not an assumed general-position
formula. The empty arrangement is handled separately and has one region.

`Lollipop.Geometry.exists_arrangement_attaining_regionFormula` in
`GeometryMaximum.lean` supplies attainment for every `n`.
`GeometrySolution` combines attainment, the unrestricted upper bound, and
finiteness into `Lollipop.Geometry.hasRegionMaximum` and
`Lollipop.Geometry.geometricClaim`.

## Module map

| Modules | Role |
| --- | --- |
| `Definitions`, `Transfers`, `Support` | Graph score, integer transfers, and minimum positive support |
| `OptimizerStructure`, `GraphStructure`, `TriangleReduction`, `BipartiteBound`, `SmallSupport` | Structure and bounds for the optimizing graph pair |
| `IntegerFormula`, `Extremal`, `GraphAttainment`, `RegionFormula` | Exact arithmetic, graph upper bound and attainment, final formula |
| `GeometryStatement`, `GeometryFiniteness`, `GeometryOutside` | Ordinary Euclidean model, finite actual regions, exterior inversion center |
| `GeometryStemObstruction`, `GeometryCircleVectors`, `GeometryObstructions`, `GeometryCircleObstruction`, `GeometryClosedCircleObstruction` | Actual `K4`/`K5` obstructions, including external tangency |
| `GeometryPairCrossings`, `GeometryFinitePairCrossings`, `GeometryPairComponents` and their total-count modules | Algebraic intersections and unconditional pair-component allowances |
| `PlaneCompactification`, `GeometryArcPaths`, `GeometryArcFamily`, `GeometryCompactifiedSets` | Inversion, actual paths, compactness, and region equivalences |
| `PlaneIntervalComponents`, `PlaneComponentCut`, `PlaneArcInsertion`, `PlaneArcIntervalInsertion`, `PlaneComponentGluing`, `PlaneLollipopInsertion` | Proved topological insertion and endpoint accounting |
| `GeometryArcIntersectionFiniteness`, `GeometryLollipopInsertion`, `GeometryPairInduction`, `GeometryRegionInduction`, `GeometryUpperBound` | Discharged geometric insertion premises and the unrestricted upper bound |
| `PlaneArcNetwork`, `PlaneArcCuts`, `PlaneArcCutConstruction`, `PlaneArcCounting` and the `GeometryArc*`/`GeometryRegion*` counting modules | Actual subdivision, planar drawing, and finite-intersection Euler count |
| `GeometryBaseConstruction`, `GeometryLowerBounds`, `GeometryCloning`, `GeometryClusterNeighborhood`, `GeometryClusterConstruction`, `GeometryAttainment` | Rational base, nearby copies, finite avoidance, and optimal crossing attainment |
| `GeometryMaximum`, `GeometrySolution`, `Palomar.Solution` | Actual region attainment, full maximum theorem, and independent Challenge alignment |

## Scope

The four selected Palomar statements include the original Euclidean
maximum. The Challenge defines ordinary circles, outward rays, and actual
connected components directly from Mathlib. Its geometric statement
requires explicit finiteness and an upper bound for every arrangement,
together with an actual attaining arrangement, for every natural `n`.
Coincident circles, overlapping stems, tangencies, shared anchors, triple
points, and `n = 0` are included in the universal clause. No crossing bound,
Euler identity, perturbation principle, or realizability assumption is a
premise of the final theorem. The exact statement correspondence appears
in [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md).
