# The lollipop problem: an all-n proof

**9 December 2026. Status: complete Lean formalization of the unrestricted geometric theorem. The full build, axiom audit, four-statement Comparator, and all configured kernel checks passed. See [VERIFICATION.md](VERIFICATION.md). This manuscript has not been externally refereed.**

The formula below was already proposed in the literature. The contribution here is a proof of the unrestricted upper bound. No priority is claimed for the formula, the four-cluster lower construction, or the geometric reduction. Research priority for the new proof has not been established.

## 1. Statement and sources

A lollipop consists of a circle and an outward radial ray starting at a point of that circle. Circle centers, positive radii, and ray directions are unrestricted. Let a(n) be the largest number of connected regions into which n lollipops divide the plane. Put

$$
\epsilon(n)=\begin{cases}1,&n\bmod 16\in\{1,2,8,14,15\},\\0,&\text{otherwise}.\end{cases}
$$

**Theorem.** For every integer n>=0,

$$
\boxed{a(n)=\left\lfloor\frac{97n^2}{32}\right\rfloor-n+1-\epsilon(n).}
$$

In particular, a(18)=964 and a(20)=1193. These are consequences of the all-n theorem, not its scope.

Primary references:

1. Matthias Paulsen, *The Lollipop Problem*, https://math.mp42.de/lollipop/ . Contains the geometric pair bounds, the five-circle lemma, and a discussion of the extremal four-lollipop arrangement.
2. Mahajan and Chopra, *A Two-Graph Refinement of Paulsen's Lollipop Bounds* (4 June 2026), https://arxiv.org/abs/2606.06064 and https://arxiv.org/html/2606.06064v1 . Supplies the two-graph reduction and the general four-cluster lower construction; its exact results stop at n<=17 and n=19.
3. David O. H. Cutler, Jonas Karlsson and N. J. A. Sloane, *Cutting a Pancake with an Exotic Knife*, https://cs.uwaterloo.ca/journals/JIS/VOL29/Sloane/sloane8.pdf , lollipop discussion around printed p. 47. Records the general four-cluster formula as an unconfirmed claim, including independent attribution to Tavor Gochman and to Mahajan–Chopra.

The following proof uses the known geometric reduction and lower construction, then proves the missing extremal graph inequality. Details of the geometric lemmas are supplied in Section 6.

## 2. The unrestricted geometric reduction

For lollipops L_i, let c_ij be the number of connected components of the
actual intersection L_i intersection L_j. This is finite even when the
intersection contains an interval or a whole circle. The upper counting
inequality is

$$
R\le n+1+\sum_{i<j}c_{ij}.
$$

This formulation covers all degeneracies directly. Choose a point outside
the arrangement and invert the plane about it, adding the common point at
infinity. Each lollipop becomes a compact circle with an attached arc from
that point. Inversion preserves the number of regions: removing one point
from an open planar component does not disconnect it.

Here is the insertion argument. For a compact set K and an injective arc,
suppose their intersection has k connected components. The preimage of that
intersection is a union of k ordered closed intervals in the arc parameter.
The initial and final free portions create no region, by Janiszewski's
nonseparation theorem. Each of the k-1 intervening gaps is a crosscut of one
old complementary component and splits that component into at most two.
Thus inserting the arc creates at most max(k-1,0) regions.

To insert a compactified lollipop, insert its tail and then the two
semicircles. Their only mutual intersections are the anchor and antipode,
and the tail meets the circle only at the anchor. The component gluing
inequality

$$
c(S)+c(T)\le c(S\cup T)+|S\cap T|
$$

for compact sets with finite intersection accounts for these shared
endpoints. It gives an increase of at most c(K intersection L). The old
arrangement and new lollipop already share infinity. Apart from that one
point, the overlap is covered by the images of the old pair intersections.
Consequently the increase is at most 1+sum_i c_i,new. Induction proves the
stated upper counting inequality, starting from the empty plane. No
region-preserving perturbation is assumed.

For finite pair intersections, subdividing the three arcs per lollipop at
all crossings gives a genuine planar drawing. Euler's formula gives the
more precise identity

$$
R=n+1+\sum_p(k(p)-1),
$$

where k(p) is the number of lollipops through the ordinary intersection
vertex p. In particular, when there are no triple points,
R=n+1+sum_{i<j}|L_i intersection L_j|. Artificial subdivision points
contribute zero. Tangencies and anchor coincidences do not invalidate this
identity.

Define D by negative inner product of the two unit stem directions.
Define E by

$$
r_i^2+r_j^2<d_{ij}^2\le(r_i+r_j)^2.
$$

The weak external inequality includes external tangency. The direction
lemma makes D K4-free, and the five-circle bilinear argument also proves
that this closed-endpoint version of E is K5-free. Pair intersections
satisfy the same 7/5/4 allowance:

$$
c_{ij}\le4+\mathbf1_{ij\in D}+\mathbf1_{ij\in E}
  +\mathbf1_{ij\in D\cap E}.
$$

One can see the finite connected cover directly. Use the circle-circle
points, the intersections of each open stem with the other circle, and
the convex intersection of the two open stems. Open stems omit anchors,
which are already included in circles. Overlapping stems therefore cost
one connected piece. If the circles coincide, their common circle and the
convex stem overlap give at most two pieces. The quadratic and inner-product
arguments prove the 7/5/4 bounds for the other pairs, including tangencies.

Writing sigma(D,E)=|D|+|E|+|D intersection E| gives

$$
R\le n+1+4\binom n2+\sigma(D,E).
$$

The rest of the upper bound is the exact two-graph theorem below. The
lower construction has finite pair intersections, no triple points, and
attains the required crossing sum, so the equality form of Euler's formula
applies to it.

For the exact graph optimization, define

$$
B(n)=\max_{\substack{a,b,c,d\in\mathbb N\\a+b+c+d=n}}
\bigl(ab+3(ac+ad+bc+bd+cd)\bigr).
$$

## 3. The missing two-graph theorem

**Theorem.** For all graphs D,E on the same n vertices, if D is K4-free and E is K5-free, then

$$
|D|+|E|+|D\cap E|\le B(n).
$$

Equality is attained by a four-type independent blow-up: E is complete between all distinct types, D is complete between distinct types except the pair 12, and the type sizes maximize B(n).

### 3.1 Integer-weighted types and endpoint transfers

Fix the original pair D,E on the n-element vertex set V. Give its vertices nonnegative integer weights m_i with sum n, and call S={i:m_i>0} the support. Each vertex i can be regarded as a type replaced by m_i independent vertices in both graphs; this blow-up preserves clique-freeness. The all-ones weighting recovers the original unweighted objective.

Among the finitely many weightings of these fixed graphs with total weight n, choose one maximizing Q; among those choose one with the smallest support. We never change an edge of D or E. All subsequent graph statements concern their restrictions to S, so every weight mentioned there is a positive integer.

For distinct types put

$$
w_{ij}=\mathbf1_{ij\in D}+\mathbf1_{ij\in E}+\mathbf1_{ij\in D\cap E}\in\{0,1,3\},\qquad w_{ii}=0.
$$

Then Q=sum_{i<j} w_ij m_i m_j = m^T W m/2.

If w_ij=0, transfer weight between i and j along m+t(e_i-e_j). Q is linear in t. The feasible interval has integer endpoints -m_i and m_j. At one endpoint Q does not decrease and a type vanishes. This contradicts support minimality. Therefore every pair of distinct support vertices belongs to D union E.

Write H=D intersection E. It is K4-free, and

$$
W=J-I+2A_H.
$$

Suppose H contains an induced path 1–2–3–4. On these coordinates set z=(1,1,-1,-1), and set all other coordinates zero. Then sum z_i=0 and z^T W z=0. For an induced 2K2 with edges 12 and 34, the same vector gives z^T W z=4. Hence Q(m+tz) is respectively linear or convex. Because the nonzero coordinates of z are ±1, the feasible interval again has integer endpoints. Explicitly its left endpoint is minus the least weight on a +1 coordinate and its right endpoint is the least weight on a -1 coordinate. A maximizing endpoint deletes at least one support vertex, introduces no new support vertex, and does not lower Q, a contradiction.

Consequently H has neither an induced P4 nor an induced 2K2. Integrality here is essential: all transfers remain within the original n-vertex optimization, so no rounding or asymptotic step is hidden.

### 3.2 A local neighborhood lemma

**Lemma.** Let H have no induced P4 or 2K2. Suppose b,c are adjacent and x is adjacent to neither. Then

$$
N_H(x)\subseteq N_H(b)\cap N_H(c).
$$

Indeed, take y adjacent to x. The four vertices x,y,b,c are distinct. If y is adjacent to neither b nor c, they induce 2K2 with edges xy and bc. If y is adjacent to b but not c, they induce the path x-y-b-c. If y is adjacent to c but not b, they induce the path x-y-c-b. These three possibilities are excluded, so y is adjacent to both b and c.

This four-vertex argument replaces the need for a connected-component or cograph classification.

### 3.3 A one-unit transfer forces a complete multipartite graph

Suppose three support vertices x,b,c induce an edge bc and an isolated vertex x in H. Interchange b,c if necessary so that m_b<=m_c. Write

$$
d_m(v)=\sum_{j\in N_H(v)}m_j.
$$

The neighborhood lemma and c not in N_H(x) give

$$
d_m(b)-d_m(x)\ge m_c.
$$

Move one unit of weight from x to b. This is feasible because m_x>=1. Since x and b are not H-adjacent and all distinct support pairs lie in D union E, the exact change in Q is

$$
\begin{aligned}
\Delta Q
&=m_x-m_b-1+2\bigl(d_m(b)-d_m(x)\bigr)\\
&\ge m_x-m_b-1+2m_c\\
&\ge m_x+m_c-1\ge1.
\end{aligned}
$$

This contradicts maximality. Thus H has no induced edge plus an isolated vertex.

Consequently the relation "equal or nonadjacent in H" is an equivalence relation on S. Its only nontrivial property is transitivity: if x is nonadjacent to b and c, then bc cannot be an edge, exactly by the preceding exclusion. Each equivalence class is independent, and all edges between distinct classes are present. Therefore H is complete multipartite. Since H is K4-free, it has at most three nonempty parts. The empty support occurs only when n=0; an edgeless H is the one-part case and is allowed.

### 3.4 Finish the extremal inequality

Suppose n>=2 and H has at most two parts. Let their total weights be a,b, with a+b=n, allowing b=0 in the edgeless one-part case. All cross-pairs have weight 3, and all within-side pairs of distinct types have weight 1. Therefore

$$
Q=3ab+\frac{a^2+b^2-\sum_i m_i^2}{2}
\le n^2-\frac n2
\le n^2-1
\le3\left\lfloor\frac{n^2}{3}\right\rfloor
\le B(n)
$$

for n>=2. Here 2ab<=n²/2 and m_i²>=m_i; the penultimate inequality uses n² mod 3 in {0,1}; and the last inequality uses a balanced three-type all-purple graph, obtainable in the definition of B by making one of m_1,m_2 zero.

If H is complete tripartite, an edge of D inside one H-part, together with one vertex from each other part, would form a K4 in D. Hence every within-part type edge is E-only. All cross-part edges are already in E, so E is complete on the type set. Since E is K5-free, there are at most four types.

With three types all three edges have weight 3. With four types there is one part of size 2; its one within-part edge has weight 1 and all other edges have weight 3. Both objectives are instances of B(n). This proves Q<=B(n), including every original unweighted pair. Cases n=0,1 are immediate.

Conversely, the four-type construction described in the theorem has D K4-free and E K5-free, and attains B(n). The abstract extremal problem is therefore solved exactly.

## 4. Geometric attainability

The four-lollipop arrangement of Cutler–Karlsson–Sloane, also discussed by Paulsen, has 5 crossings between one designated pair and 7 between every other pair. The published lower construction replaces these four lollipops by clusters of sizes m_1,...,m_4. Each pair in one cluster has 4 crossings. Cross-cluster pairs preserve the base arrangement's 5/7 crossing table. Thus

$$
C=4\sum_i\binom{m_i}{2}+5m_1m_2+7\sum_{\substack{i<j\\(i,j)\ne(1,2)}}m_im_j
=4\binom n2+3\sum_{i<j}m_im_j-2m_1m_2.
$$

The formal construction uses a simultaneous pivot family. For a base
lollipop with center c, radius r, and unit direction u, put P=c+(r/2)u.
For a nearby unit direction v, keep the radius r and use center
c(v)=P-(r/2)v with stem direction v. Distinct copies have two circle
intersections, each anchor lies strictly inside the other circle and hence
its stem exits that circle once, and their outward stems are disjoint.
Thus every distinct within-cluster pair has exactly four crossings.

Parametrize the nearby unit directions by

$$
v(t)=\frac{(u_x-tu_y,\ u_y+tu_x)}{\sqrt{1+t^2}}.
$$

The strict cross-cluster inequalities persist in a sufficiently small
common neighborhood of t=0. For each previously chosen intersection,
anchor, or antipode, only finitely many parameters put that point on a new
carrier. The analogous moving-anchor and moving-antipode exclusions are
also finite. Inductively choose a fresh parameter in the neighborhood
outside their finite union. This preserves the 5/7 cross-cluster table,
prevents triple points, and avoids all other carriers at both circle cut
points. Arbitrary finite cluster sizes are therefore realized.

[GEOMETRIC_CONSTRUCTION.md](GEOMETRIC_CONSTRUCTION.md) gives the exact
rational base, the crossing table, the pivot calculation, and the Lean
module map. Zero-sized clusters are allowed.

Combining this lower bound with Section 3 gives

$$
a(n)=1+n+4\binom n2+B(n)=2n^2-n+1+B(n).
$$

## 5. Evaluate the integer maximum

Set s=m_1+m_2 and t=n-s. For fixed s,t, balance m_1,m_2 and balance m_3,m_4. Then

$$
B(n)=\max_{0\le s\le n,\ s\in\mathbb Z}
\left(3s(n-s)+\left\lfloor\frac{s^2}{4}\right\rfloor
+3\left\lfloor\frac{(n-s)^2}{4}\right\rfloor\right).
$$

The quantity inside this maximum is

$$
\frac{33n^2}{32}-2\left(s-\frac{3n}{8}\right)^2
-\frac{(s\bmod2)+3((n-s)\bmod2)}4.
$$

Within each parity class the last term is fixed, so choose the nearest integer of that parity to 3n/8. Translating n to n+16 and s to s+6 preserves parity and the squared offset, increasing the value by 33n+264. Checking the nearest even and odd choices for residues 0,...,15 gives:

| n mod 16 | B(n) at the representative n | floor(33n²/32)-B(n) |
|---:|---:|---:|
|0|0|0|
|1|0|1|
|2|3|1|
|3|9|0|
|4|16|0|
|5|25|0|
|6|37|0|
|7|50|0|
|8|65|1|
|9|83|0|
|10|103|0|
|11|124|0|
|12|148|0|
|13|174|0|
|14|201|1|
|15|231|1|

For n>=3 the center 3n/8 is more than one unit from both endpoints 0,n, so a nearest integer of each parity lies in the allowed interval. The cases n=0,1,2 follow by direct inspection; in particular, at n=0 the even choice s=0 wins over the unrestricted odd choices. The translation therefore proves the same correction for every n>=0. Hence B(n)=floor(33n²/32)-epsilon(n). Substitution yields the stated formula for a(n).

## 6. Direct proofs of the geometric facts

These are known ingredients, included to make the upper-bound argument checkable without relying on a drawing.

### Two ray-circle crossings force d²>r²+s²

Let the first circle have radius r and center c_1, the second radius s and center c_2. A point on the first outward ray is c_1+lambda u, lambda>=r, with |u|=1. Put d=|c_2-c_1| and b=(c_2-c_1) dot u. Its intersections with the second circle solve

$$
\lambda^2-2b\lambda+d^2-s^2=0.
$$

Two transverse roots greater than r require b>r and r²-2br+d²-s²>0. Thus

$$
r<b<\frac{r^2+d^2-s^2}{2r},
$$

and d²>r²+s² follows.

### Intriguing pairs and close pairs

For crossing intriguing circles, the preceding inequality rules out two crossings by either outward ray. If each ray has one crossing with the other circle, each ray starts inside the other disk. They cannot then meet: if P were their meeting point and delta_i=|P-c_i|-r_i, the first starting point inside the second disk implies delta_2<delta_1 by the triangle inequality, while the other starting point gives the reverse inequality. Therefore the pair has at most 4 crossings, including its two circle-circle crossings.

For noncrossing circles, there are at most 5 crossings trivially. If they are nested, the outer-circle ray cannot enter the outer disk, while the inner-circle ray starts inside it and exits once. For externally disjoint circles the sight cones from their centers have half-angles asin(s/d) and asin(r/d). Their sum is less than 90 degrees because d>r+s. Thus, if both rays hit the other circle, their directions are more than 90 degrees apart. In particular, a close noncrossing pair has at most 3 crossings. This proves both the intriguing-pair bound 5 and the close-and-intriguing bound 4.

For a close pair of crossing circles, the pattern of two crossings by each ray is impossible. If it occurred, d²>r²+s², so asin(s/d)+asin(r/d)<90 degrees; the two rays again lie in opposite sight cones and cannot be close.

The only remaining pattern with six or more crossings would be ray-circle counts (2,1), together with a ray-ray intersection P. Let ray 1 be the two-hit ray. The start of ray 2 is inside disk 1, so delta_1<delta_2. At P the derivative of squared distance to center 2 along ray 1 is nonnegative because u_1 dot u_2>=0. Since P is outside circle 2, it is after both ray 1-circle 2 crossings, rather than before them. Consequently the segment from ray 1's starting point to P crosses disk 2. Its length delta_1 is strictly larger than dist(P,disk 2)=delta_2, a contradiction. Hence close pairs have at most 5 crossings. The unrestricted pair bound 7 is simply 2+2+2+1.

### Four stems and five circles

Among the four successive angular gaps of four stem directions, at least one is at most 90 degrees. Thus D contains no K4.

Here is Paulsen's five-circle argument. Suppose five circles were pairwise non-intriguing. Then every pair crosses and has d_ij²>r_i²+r_j², while d_ij<r_i+r_j. For center x_i in R² form

$$
v_i=(1,r_i^2-|x_i|^2,x_i)/r_i\in\mathbb R^4
$$

and use the symmetric bilinear form

$$
\langle(\alpha,\beta,x),(\alpha',\beta',x')\rangle
=(\alpha\beta'+\beta\alpha')/2+x\cdot x'.
$$

Then <v_i,v_i>=1 and -1 < <v_i,v_j> < 0 for i!=j. Five vectors in R4 are linearly dependent. Because their first coordinates are positive, a nonzero dependence has coefficients of both signs. Write it as a positive combination on each side. One side has at most two vectors. Take the bilinear product with the unweighted sum of the vectors on that smaller side. Each contribution from that side is positive (1, or 1+an inner product greater than-1), whereas every contribution from the other side is negative. Contradiction. Thus E contains no K5.

## 7. Verification and limitations

The mathematical argument uses exact integer weights and has no unresolved large-n case, geometric radius restriction, or fixed-n cutoff. Agent review of the graph reduction, geometric prerequisites, lower duplication, and rounding found no material gap in the proposed paper proof. The review notes are in [mathematical-review.md](../audit/mathematical-review.md). This is an internal review, not independent human refereeing.

The Lean proof uses no external computational certificates or scripts. Its only finite arithmetic split is over the 16 residues modulo 16; the graph argument applies to arbitrary finite vertex sets. Claims of diagnostic computations in an earlier manuscript are not used as verification evidence here. The observed evidence is recorded in [VERIFICATION.md](VERIFICATION.md).

The complete formalization of the original geometric statement is described in [FORMAL_PROOF.md](FORMAL_PROOF.md), including the graph bound, geometric pair components, unrestricted region upper bound, and actual attainment. The full theorem is `Lollipop.Geometry.geometricClaim`; its statement alignment appears in [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md), and observed build and checker results appear in [VERIFICATION.md](VERIFICATION.md). External referee and journal acceptance have not been established. The already-known formula and construction must be credited separately from the proof above. The literature check establishes the gap in the sources inspected; it cannot establish absolute priority over every unpublished or unindexed work.
