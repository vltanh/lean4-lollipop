# Prior work on the lollipop problem

[Cutler, Karlsson, and Sloane, *Cutting a Pancake with an Exotic Knife*](https://cs.uwaterloo.ca/journals/JIS/VOL29/Sloane/sloane8.pdf)
study the lollipop among plane-cutting curves and give the stem-direction
obstruction. Their §15 describes Karlsson's four-lollipop arrangement.
[OEIS A389624](https://oeis.org/A389624) records the region-count sequence.

[Matthias Paulsen, *The Lollipop Problem*](https://math.mp42.de/lollipop/)
gives a circle-angle obstruction, a bilinear proof that it applies to
some pair among any five circles, and bounds for pairs of lollipops.
Paulsen obtains the exact values at $n=5,6,7,10$ and the general maximum
when all radii are equal.

[Siddhartha Mahajan and Paras Chopra, *A Two-Graph Refinement of Paulsen's Lollipop Bounds*](https://arxiv.org/abs/2606.06064v1)
formulate the edge-score problem for a $K_4$-free graph and a $K_5$-free
graph. Their theorem gives exact values through $n=17$ and at $n=19$,
and gives $964\le a(18)\le965$ and $1193\le a(20)\le1194$.
Appendix B describes the lower construction obtained by replacing each
member of Karlsson's arrangement by a cluster.

Section 15.3 of Cutler, Karlsson, and Sloane records the candidate
optimization
```text
max {3 Σ_{i < j} m_i m_j − 2 min_{i < j} m_i m_j : Σ_i m_i = n}
```
and credits independent work by Tavor Gochman and by Mahajan and Chopra.
Relabel the indices so the pair of minimum product is the first pair.
This gives the quartet optimization in the [manuscript](paper/main.pdf),
which proves the unrestricted graph upper bound and proves that its
optimal sizes attain the region maximum.
