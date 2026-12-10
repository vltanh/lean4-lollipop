# The lollipop problem, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-lollipop/actions/workflows/lean_action_ci.yml/badge.svg?branch=main&event=push)](https://github.com/vltanh/lean4-lollipop/actions/workflows/lean_action_ci.yml?query=branch%3Amain+event%3Apush)

Draw a circle in the plane and extend an outward ray from one point on its
circumference. How many regions can a family of these lollipops cut out?
The Lean proof gives the exact maximum for every family size, with arbitrary
positive radii, centers, and directions. [Manuscript (PDF)](docs/paper/main.pdf) · [LaTeX source and build](docs/paper/README.md)

![Four colored circles with outward rays and marked anchors. The ray of the small purple circle misses the large blue circle.](docs/figures/base-arrangement.png)

*The base arrangement for the lower bound. Lollipops 1 and 2 meet at five
points, and every other pair meets at seven. Nearby copies of each base
lollipop give the four clusters.*

## Try the C++ generator

```sh
make -C cpp
cpp/optimal_configuration 4
```

Give the program a family size to get the maximum region count and exact
coordinates for an arrangement that attains it. [Build requirements and output format](cpp/README.md)

[Gallery for $n=1$ through $20$](cpp/README.md#gallery-for-sizes-1-through-20) · [A closer look at $n=20$](cpp/README.md#twenty-lollipops)

## The maximum

For every natural number $n$, the greatest possible number of regions is

$$
a(n)=\left\lfloor\frac{97n^2}{32}\right\rfloor-n+1-\varepsilon(n),
\qquad
\varepsilon(n)=\mathbf 1_{\{1,2,8,14,15\}}(n\bmod16).
$$

The empty arrangement leaves one region. The formula gives $a(4)=45$,
$a(18)=964$, and $a(20)=1193$.

## Definitions

A lollipop with center $c$, radius $r>0$, and unit direction $u$ consists of
the circle $\{p:\|p-c\|=r\}$ and the ray $\{c+tu:t\ge r\}$. The regions are
the connected components of the complement of the union of the carriers.

`HasEuclideanRegionMaximum n k` says that every family of size `n` has
finitely many regions and at most `k` of them, and that a family attains
`k`. The universal clause includes coincident circles, overlapping rays,
tangencies, and multiple intersections. [Lean definitions](Palomar/Challenge.lean) · [Statement alignment](docs/STATEMENT_FIDELITY.md)

## Results

The [Challenge](Palomar/Challenge.lean) states the results using Mathlib,
and the [Solution](Palomar/Solution.lean) proves them. The declarations
below are in `LollipopChallenge`.

| Declaration | Statement |
| --- | --- |
| `regionFormula_isEuclideanMaximum` | Every family satisfies the region bound, and a Euclidean family attains it for every size. |
| `twoGraph_bound` | For a $K_4$-free graph $D$ and a $K_5$-free graph $E$ on the same vertex set, the sum of their edge counts and their common edge count is at most $\lfloor 33n^2/32\rfloor-\varepsilon(n)$. |
| `graphBound_isGreatest_graphs` | That graph bound is the greatest score over actual pairs of graphs on `Fin n`. |
| `graphBound_isGreatest` | The same value is the greatest score over nonnegative integer cluster sizes of sum $n$. |
| `rationalGenerator_correct` | For the prescribed cluster sizes the rational placement loop terminates, and each completed run attains and reports the region maximum with no triple carrier points. |

## Proof outline

The upper bound uses the number of connected components in each pair
intersection. Inversion sends all rays to arcs with a common endpoint.
An arc insertion can add a region only in a gap between occupied
intervals. Counting those gaps as each lollipop is inserted bounds the
number of regions by $n+1$ plus the pair-component sum.

Two graphs record which pairs admit extra intersection components.
Obtuse stem directions give a $K_4$-free graph, and a circle-distance
condition gives a $K_5$-free graph. Integer transfers on a
minimum-support optimizer force the common edges to form a complete
multipartite graph. A sum of squares and arithmetic modulo $16$ give
the exact score.

For attainment, rational coordinates realize the crossing pattern in
the figure. Rotating copies about a pivot gives four intersections
within each cluster. Finite parameter avoidance excludes triple
points, and Euler's formula turns the attained intersection count
into the region count.

| Stage | Lean |
| --- | --- |
| Pair components and geometric obstructions | [GeometryPairComponents](Lollipop/GeometryPairComponents.lean), [GeometryClosedCircleObstruction](Lollipop/GeometryClosedCircleObstruction.lean) |
| Insertion and unrestricted region bound | [PlaneArcIntervalInsertion](Lollipop/PlaneArcIntervalInsertion.lean), [GeometryUpperBound](Lollipop/GeometryUpperBound.lean) |
| Integer transfers and exact optimization | [Extremal](Lollipop/Extremal.lean), [IntegerFormula](Lollipop/IntegerFormula.lean) |
| Attaining clusters and Euler counting | [GeometryClusterConstruction](Lollipop/GeometryClusterConstruction.lean), [GeometryRegionCount](Lollipop/GeometryRegionCount.lean), [GeometryMaximum](Lollipop/GeometryMaximum.lean) |

## Prior work

Matthias Paulsen proved the circle obstruction and solved the equal-radius
variant. Siddhartha Mahajan and Paras Chopra developed the two-graph
reduction, obtained the exact values through $n=17$ and at $n=19$, and
described the four-cluster lower construction based on Jonas Karlsson's
arrangement. [Paulsen](https://math.mp42.de/lollipop/) · [Mahajan and Chopra](https://arxiv.org/abs/2606.06064v1)

David O. H. Cutler, Jonas Karlsson, and Neil J. A. Sloane recorded
the general candidate and credited independent work by Tavor Gochman
and by Mahajan and Chopra. The Lean development proves the unrestricted
upper bound and realizes the matching lower bound for every size.
[Cutting a Pancake with an Exotic Knife, §15.3](https://cs.uwaterloo.ca/journals/JIS/VOL29/Sloane/sloane8.pdf) · [Literature notes](docs/LITERATURE.md)

## Verification

Lean is pinned at `v4.36.0`. The axiom audit checks the proof library and
Solution, and Comparator checks that the Solution proves the standalone
Challenge. The reproduction commands include the Mathlib and TauCeti
caches. [Verification guide](docs/verification.md) · [Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

```sh
export LAKE_CONFIG=.github/lake-cache.toml
lake exe cache get
lake cache get --package=TauCeti --repo=TauCetiProject/TauCeti \
  --rev=d91980bdc255e6e50506be147ad9bcb88eb9fcc0 \
  --service=tauceti-public --mappings-only
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake comparator --config Palomar/comparator.json --paranoid
```

## Layout

```text
Lollipop/          Two-graph optimization, planar topology, and Euclidean proof
Palomar/           Challenge, Solution, Comparator configuration, and metadata
PaperLib/          Vendored planar-drawing and Euler formula modules
docs/              Proof guide, verification, literature, and credits
docs/paper/        Manuscript PDF and LaTeX source
cpp/               C++ generator, usage guide, and example arrangements
scripts/           Axiom audit and shared-definition check
```

## Credits

The-Anh Vu-Le directs the work. [Credits](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE). [PaperLib license and provenance](third_party/PaperLib-sources.json)
