# The lollipop problem

This repository contains an all-n mathematical proof and a complete Lean
formalization of the unrestricted lollipop region maximum. The development includes the exact
extremal graph bound, all geometric pair bounds, actual planar connected
components, degenerate arrangements, and attaining Euclidean constructions.

For a circle with an outward radial ray, let $a(n)$ be the maximum number of
regions made by $n$ such lollipops, with arbitrary centers, positive radii and
directions. The formalization proves, for every natural $n$,

$$
a(n)=\left\lfloor\frac{97n^2}{32}\right\rfloor-n+1-\epsilon(n),
\qquad
\epsilon(n)=
\begin{cases}
1,&n\bmod16\in\{1,2,8,14,15\},\\
0,&\text{otherwise}.
\end{cases}
$$

In particular, the formula gives $a(18)=964$ and $a(20)=1193$.

## Contribution and prior work

The formula and the four-cluster lower construction were already proposed in
the literature. The proposed contribution is an unrestricted proof of the
two-graph upper bound left open by the inspected sources. Research priority
for this proof has not been established. For graphs $D,E$ on the same $n$ vertices, with
$D$ containing no $K_4$ and $E$ containing no $K_5$,

$$
|D|+|E|+|D\cap E|
\leq \left\lfloor\frac{33n^2}{32}\right\rfloor-\epsilon(n).
$$

The bound is the maximum of

$$
m_1m_2+3(m_1m_3+m_1m_4+m_2m_3+m_2m_4+m_3m_4),
\quad m_i\in\mathbb N,\quad\sum_i m_i=n.
$$

The proof optimizes integer weights on the original graphs and chooses a
maximizer with the fewest positive weights. Two- and four-coordinate transfers
exclude missing union edges, induced four-vertex paths, and two disjoint
induced edges. A local neighborhood argument and a one-unit transfer force the
intersection graph to be complete multipartite. A triangle reduces the
positive support to at most four vertices; the triangle-free case satisfies
a smaller bound. No large enumeration, external solver, or fixed-size cutoff
is used in the proof.

## Formal scope and verification

The full theorem is `Lollipop.Geometry.geometricClaim` in
[GeometrySolution.lean](Lollipop/GeometrySolution.lean). For every natural
`n`, it asserts that every arrangement has finitely many actual connected
regions and at most the stated number, and that some arrangement attains it.
Centers, positive radii, and unit stem directions are unrestricted. Coincident
circles, overlapping stems, tangencies, triple points, and `n = 0` are included.

The upper proof counts connected components of pair intersections. Inversion
turns all outward stems into compact arcs sharing one point at infinity.
A proved arc-insertion inequality and component-gluing argument handle
shared intervals directly. The lower proof constructs arbitrarily large
four-cluster arrangements with finite pair intersections and no triple points;
a genuine planar-drawing Euler theorem counts their actual regions.

The independent [Challenge](Palomar/Challenge.lean) imports Mathlib only and
states the geometric maximum using ordinary real coordinates and connected
components. The [Solution](Palomar/Solution.lean) supplies that theorem together
with the three graph and arithmetic results. No geometric realization,
region-count identity, or perturbation principle is assumed as an axiom.

**The complete geometric development passed the full Lean build, the
1,436-declaration proof-library axiom audit, and Comparator with all
configured kernel checks** at commit
[`2eee33f2fd181434b179223fc9eb0ce5d131d0d7`](https://github.com/vltanh/lean4-lollipop/commit/2eee33f2fd181434b179223fc9eb0ce5d131d0d7),
in [workflow run 48459643346](https://github.com/vltanh/lean4-lollipop/actions/runs/48459643346).
All four selected statements, including the full geometric maximum, were
accepted by Lean default, Lean paranoid, Lean4Lean, NanoDa, con-leche, and
con-ron. The earlier
[graph-only baseline](audit/verification-graph-baseline.json) is retained
as a separate historical record.

The exact evidence is recorded in [VERIFICATION.md](docs/VERIFICATION.md),
with [statement alignment](docs/STATEMENT_FIDELITY.md) and the
[construction proof](docs/GEOMETRIC_CONSTRUCTION.md). Palomar registration
and external mathematical review are separate and are not claimed here.

## Read and build

- [Full mathematical proof](docs/PROOF.md).
- [Literature and credit](docs/LITERATURE.md).
- [Mathematical review](audit/mathematical-review.md).
- [Palomar preparation](docs/PALOMAR.md).
- [Challenge](Palomar/Challenge.lean), [Solution](Palomar/Solution.lean), and
  [Comparator configuration](Palomar/comparator.json).

The project pins Lean `v4.36.0` and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and TauCeti
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, with a committed dependency manifest.
The vendored planar-drawing Euler modules retain their upstream Apache-2.0
license and exact source provenance in [third_party](third_party).

```sh
lake exe cache get
LAKE_CONFIG=.github/lake-cache.toml lake cache get --package=TauCeti --repo=TauCetiProject/TauCeti --rev=d91980bdc255e6e50506be147ad9bcb88eb9fcc0 --service=tauceti-public --mappings-only
LAKE_CONFIG=.github/lake-cache.toml lake build Lollipop Palomar.Solution Palomar.Challenge
lake comparator --config Palomar/comparator.json --paranoid
```

The Comparator command uses Linux and `bubblewrap`; the workflow installs
that sandbox dependency. The `--paranoid` flag runs the independent checkers
bundled with the pinned Lean release. Their source references are recorded in
[the toolchain audit](audit/toolchain-checkers.json).
The workflow runs the axiom audit separately from compilation and the
Comparator checks. The [verification record](docs/VERIFICATION.md) gives
the exact checked revision, coverage, and observed results.

The Challenge intentionally contains statement holes. It is not imported by
the solution or by the proof library. The complete proof library passed the
allowlist audit for `propext`, `Classical.choice`, and `Quot.sound` in the
revision recorded above.

## Credit and license

The known geometry and construction are due to Cutler, Karlsson, Sloane,
Paulsen, and the authors cited in [LITERATURE.md](docs/LITERATURE.md). The known
all-size candidate is credited in the literature to Tavor Gochman and,
independently, Mahajan and Chopra. This project claims no priority for that
formula or construction.

Research and formalization were developed under the direction of The-Anh
Vu-Le with AI assistance. The code and original manuscript are released under
[Apache-2.0](LICENSE). Upstream mathematical results and Mathlib retain their
original attribution.
