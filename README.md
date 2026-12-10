# The lollipop problem

This repository contains a proposed all-n mathematical proof of the unrestricted
lollipop region formula and a Lean development of its exact extremal graph
maximum, including attaining graph pairs and the integer optimization.

For a circle with an outward radial ray, let $a(n)$ be the maximum number of
regions made by $n$ such lollipops, with arbitrary centers, positive radii and
directions. The manuscript gives a proposed proof of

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

The Lean targets are the **unconditional all-size two-graph inequality**, the
**exact four-cluster integer maximum**, and **attaining graph pairs on every
`Fin n`**. The latter statement makes the formula the greatest edge score
among actual `K4`-free/`K5`-free graph pairs, including `n = 0`. The development
uses ordinary Mathlib simple graphs and explicit finite integer sums. It does
not define the answer to be the proposed formula or assume the main graph
inequality. At commit `b50eefd60a34be748949fa3859489d24e291c538`,
[workflow run 48439806128](https://github.com/vltanh/lean4-lollipop/actions/runs/48439806128)
passed the complete build, an axiom audit of 416 declarations under
`Lollipop`, and Comparator verification of all three selected theorems.
The audit allowed only `propext`, `Classical.choice`, and `Quot.sound`.
Lean default, Lean paranoid, Lean4Lean, NanoDa, con-leche, and con-ron all
accepted the exported solution.

The manuscript also gives the geometric application and its proposed proof. The Lean
development does **not yet prove** the complete equivalence with connected
regions of arbitrary Euclidean lollipop arrangements. The geometric pair
bounds, generic-position argument, Euler region count, and arbitrary-size
geometric attainment are therefore outside the selected Palomar graph
statement. See [the scope record](docs/STATEMENT_FIDELITY.md).

The geometry source now includes real-plane ray--circle intersection bounds
and compiled proofs that the actual stem and circle obstruction graphs are
`K4`-free and `K5`-free. A further module applies the graph inequality to
these graphs for every finite lollipop family. These modules compiled in the
same complete build; the graph-score statement still needs the
crossing and region-count bridges to establish the geometric maximum.

The verification result for the submitted revision is recorded in
[VERIFICATION.md](docs/VERIFICATION.md). Source text without proof placeholders
is not a substitute for a successful Lean build. Palomar registration and
external mathematical review are separate steps and are not claimed here.

## Read and build

- [Full mathematical proof](docs/PROOF.md).
- [Literature and credit](docs/LITERATURE.md).
- [Mathematical review](audit/mathematical-review.md).
- [Palomar preparation](docs/PALOMAR.md).
- [Challenge](Palomar/Challenge.lean), [Solution](Palomar/Solution.lean), and
  [Comparator configuration](Palomar/comparator.json).

The project pins Lean `v4.36.0` and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with a committed dependency manifest.

```sh
lake exe cache get
lake build Lollipop Palomar.Solution Palomar.Challenge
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
the solution or by the proof library. The proof library passed the allowlist
audit for `propext`, `Classical.choice`, and `Quot.sound`.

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
