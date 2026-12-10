# The formal graph proof

The selected Lean claims are the unrestricted two-graph upper bound, the
exact four-cluster integer maximum, and the exact maximum over graph pairs
on every `Fin n`. At commit `b50eefd60a34be748949fa3859489d24e291c538`,
[workflow run 48439806128](https://github.com/vltanh/lean4-lollipop/actions/runs/48439806128)
passed complete compilation, the 416-declaration `Lollipop` axiom audit,
and Comparator with `--paranoid` for the three selected statements. All
configured kernels accepted the exported solution. The proofs follow this
route.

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
This construction and its selected proof entry point compiled in the
complete build recorded above.

## 5. Applying the graph bound to geometric obstruction graphs

Additional sources construct the graphs from actual lollipops with real
centers, positive radii, and unit directions. Stem adjacency means that the
direction scalar product is negative. Circle adjacency means that the
squared center distance lies strictly between the sum of the squared radii
and the square of their sum.

The stem source uses a positive-definite form in the plane to rule out four
pairwise negative direction products. The circle sources realize each circle
as a vector in a four-dimensional bilinear space with a positive linear
functional, then apply the five-vector obstruction. These give proof sources
for `K4`-freeness and `K5`-freeness of the actual graphs.

`Lollipop.Geometry.geometric_obstruction_score_le` applies the unrestricted
graph theorem without clique-freeness or general-position hypotheses on the
family. These sources compiled in the same complete build. Their conclusion
bounds the obstruction-graph score; crossing counts and complementary
regions still require the separate geometric bridges below.

## Module map

| Module | Role |
| --- | --- |
| `Definitions` | Ordinary graph edge score and pair-weight matrix |
| `Transfers`, `Support` | Integer optimization and restriction to positive support |
| `OptimizerStructure`, `GraphStructure` | Transfer obstructions and complete multipartite intersection |
| `TriangleReduction`, `BipartiteBound`, `SmallSupport` | Triangle and triangle-free estimates |
| `IntegerFormula` | Exact integer maximum and attaining quartets |
| `Extremal` | Unrestricted graph upper bound |
| `GraphAttainment` | Attaining graphs and the exact graph maximum on every `Fin n` |
| `GeometryStatement` | Real-plane model, full unproved region claim, and ray--circle lemmas |
| `GeometryObstructions` | Abstract five-vector obstruction in dimension at most four |
| `GeometryCircleVectors`, `GeometryCircleObstruction` | Circle embedding and actual `K5`-free circle graph |
| `GeometryStemObstruction` | Actual `K4`-free stem graph |
| `GeometryGraphBound` | Graph-score bound for every actual lollipop family |
| `Palomar.Challenge`, `Palomar.Solution` | Matched selected statements and proof entry points |

## Scope

The three selected Palomar statements concern ordinary graphs and integer
optimization. Separate geometry modules model subsets of the real plane and
state the full connected-region problem, but do not yet prove that problem.
The total pair-crossing bound, generic perturbation, Euler region identity,
and geometric cluster construction remain separate arguments in the
manuscript. They are not additional Lean axioms or hidden hypotheses of the
selected graph theorems. The successful Comparator and independent-kernel
results cover the three selected graph/arithmetic claims. The additional
geometry modules passed compilation and the `Lollipop` axiom audit; their
statements are outside that Comparator export.
