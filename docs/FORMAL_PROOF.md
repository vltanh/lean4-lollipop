# The formal graph proof

The selected Lean claims are the unrestricted two-graph upper bound and the
exact four-cluster integer maximum. The proof sources follow this route;
their mechanical verification status is recorded separately.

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

## Scope

None of these Lean declarations treats lollipops as subsets of the plane or
counts connected regions. The geometric reduction, generic perturbation,
Euler region identity, and geometric cluster construction remain separate
arguments in the manuscript. They are not additional Lean axioms or hidden
hypotheses of the selected graph theorems.
