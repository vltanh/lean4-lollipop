# The actual geometric construction

The lower bound uses explicit Euclidean lollipops and a finite avoidance
argument. No realizability assumption is part of the final attainment
theorem.

Verification checkpoint: [CI26](https://github.com/vltanh/lean4-lollipop/actions/runs/48459643346)
at commit `2eee33f2fd181434b179223fc9eb0ce5d131d0d7` passed the complete
Lean build and proof-library axiom audit: all 1,436 audited declarations
use only `propext`, `Classical.choice`, and `Quot.sound`. Comparator accepted
all four selected statements, and all six configured kernel-checking modes
passed: Lean paranoid, lean4lean, nanoda, con-leche, con-ron, and Lean default.
This verifies the actual Euclidean maximum theorem, the construction and
unrestricted arc insertion proofs below, and all four Palomar solution
statements.

For a lollipop with center `c`, positive radius `r`, and unit vector `u`,
the circle is `|p-c|² = r²`, and the stem is `c + t u` for `t ≥ r`.
All intersection counts below count actual points of these subsets of the
plane.

## Four exact base lollipops

`GeometryBaseConstruction.lean` uses the following rational data:

| Type | Center | Radius | Unit direction |
|---|---|---|---|
| 0 | `(-109/10, 11/25)` | `10` | `(1, 0)` |
| 1 | `(0, 0)` | `1` | `(12/13, 5/13)` |
| 2 | `(141/20, -31/4)` | `10` | `(-3/5, 4/5)` |
| 3 | `(7, 423/50)` | `10` | `(-3/5, -4/5)` |

Every pair of circles has two intersections, and every pair of stems has
one intersection beyond both anchors. Each stem meets each other circle
twice, except the stem of type 1, which misses the circle of type 0.
Consequently the pair of types 0 and 1 has five intersections, and each
of the other five pairs has seven.

| Type pair | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| 0 | — | 5 | 7 | 7 |
| 1 | 5 | — | 7 | 7 |
| 2 | 7 | 7 | — | 7 |
| 3 | 7 | 7 | 7 | — |

The proof checks strict squared-distance and discriminant inequalities,
as well as exact ray intersection parameters. `GeometryLowerBounds.lean`
constructs the circle-circle and ray-circle intersections using real
square roots and proves that they are distinct. The numerical checks are
rational arithmetic within Lean.

## Arbitrarily many nearby copies

Fix a lollipop `(c,r,u)` and put

`P = c + (r/2) u`.

For a unit vector `v`, the corresponding copy has center

`c(v) = P - (r/2) v`,

radius `r`, and direction `v`. The original lollipop is recovered when
`v = u`.

The anchor of this copy is `P + (r/2) v`. For distinct unit vectors `v,w`,
the proof establishes the identity

`|anchor(v) - c(w)|² + |c(v) - c(w)|² = r²`.

Since the centers are distinct, each anchor lies strictly inside the
other circle. The two circles cross twice. Each outgoing stem exits the
other disk once, and the two stems are disjoint. These four intersections
are distinct because neither anchor belongs to the other carrier.
Thus every pair of distinct copies in one cluster has exactly four
intersections.

`GeometryCloning.lean` parametrizes the direction by

`v(t) = ((u₁ - t u₂), (u₂ + t u₁)) / sqrt(1 + t²)`.

This is a continuous, injective family of unit vectors and has `v(0)=u`.
All strict conditions defining a five-intersection or seven-intersection
pair are open in the centers, radii, and directions. Hence one common
positive parameter interval preserves every required intersection count
between the four clusters. This is the content of
`GeometryStrictPairs.lean` and `GeometryClusterNeighborhood.lean`.

## Avoiding multiple intersections

A fixed point lies on only finitely many copies from one parameter
family. For circles, the possible centers lie both on the pivot circle
of radius `r/2` and on a circle of radius `r` about the fixed point. These
circles have at most two intersection points; if their centers agree,
their unequal radii give no intersection. For stems, the stems of
distinct copies are disjoint, so there is at most one possible parameter.

Copies can therefore be chosen inductively inside the common open
parameter interval. At each step the proof excludes the finitely many
previous parameters and the finitely many parameters that hit a previous
pair intersection. The result has no point shared by three carriers.
The same argument also avoids intersections between one copy's antipode
and another carrier. Here the antipode lies on a circle of radius `3r/2`,
which differs from both base radii `1` and `10`.

`GeometryClusterConstruction.lean` carries out this finite induction for
any prescribed sequence of the four types. `GeometryAttainment.lean`
then applies the already proved optimal integer cluster sizes. Its
conclusion supplies an actual arrangement with finite pair intersections,
no triple intersections, and exactly the optimal total crossing count.

## Overlaps in the upper bound

The upper bound does not require moving an arbitrary input arrangement
into general position. For a compact old set `K` and an injective arc
`γ`, the insertion proof counts the connected components of
`K ∩ range γ`, allowing overlap along whole intervals.

The preimage of the intersection is a compact subset of the unit interval.
If it has `m` connected components, `PlaneIntervalComponents.lean`
writes it as exactly `m` ordered closed intervals. The first and last
free tails do not create a complementary component, by Janiszewski's
theorem. Every gap between consecutive intervals is a crosscut of one
old complementary component and creates at most one new component.
Therefore insertion creates at most `m - 1` components, with natural
subtraction giving zero when `m = 0`.

`PlaneComponentCut.lean` proves the passage from componentwise cuts to
the global count. `PlaneArcInsertion.lean` supplies the crosscut and
connected-overlap cases. `PlaneArcIntervalInsertion.lean` proves the full
ordered-interval induction and identifies the parameter components with
the actual planar intersection components through a homeomorphism.
