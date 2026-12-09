# Literature and attribution audit

**Checked 9 December 2026.** This is an account of the sources inspected, not
a claim to have ruled out all unpublished or unindexed proofs.

## The geometric inputs

Matthias Paulsen's [The Lollipop Problem](https://math.mp42.de/lollipop/)
introduces the circle-angle obstruction alongside the stem-direction
obstruction. It supplies the pairwise crossing bounds, the forced intriguing
pair among five circles, exact values at (n=5,6,7,10), and a full solution
for the equal-radii variant. The present problem permits unequal positive
radii. Paulsen also explains duplication of Karlsson's four-lollipop
arrangement and its resulting lower bounds.

## The two-graph reduction

Siddhartha Mahajan and Paras Chopra,
[A Two-Graph Refinement of Paulsen's Lollipop Bounds](https://arxiv.org/abs/2606.06064v1),
4 June 2026, formulate the two-graph objective

\[
C\leq4\binom n2+|D|+|E|+|D\cap E|,
\quad D\text{ is }K_4\text{-free},\quad E\text{ is }K_5\text{-free}.
\]

Their Theorem 1 proves the exact values through (n=17), and at (n=19).
It leaves (964\leq a(18)\leq965) and
(1193\leq a(20)\leq1194). Appendix B describes the general four-cluster
construction. The current arXiv record inspected lists only version 1.
This manuscript therefore does not supply an already-verified unrestricted
upper bound that can simply be imported as the new result.

## The all-n formula was already claimed

David O. H. Cutler, Jonas Karlsson, and Neil J. A. Sloane,
[Cutting a Pancake with an Exotic Knife](https://cs.uwaterloo.ca/journals/JIS/VOL29/Sloane/sloane8.pdf),
Journal of Integer Sequences 29 (2026), Article 26.4.5, Section 15.3,
printed page 47, records an all-(n) candidate. The same account is in
[arXiv version 4](https://arxiv.org/abs/2511.15864v4), dated 18 July 2026.
It credits independent work by Tavor Gochman and by Mahajan and Chopra,
while explicitly describing the general claim as unconfirmed.

Their displayed optimization is

\[
F(n)=\max_{m_1+\cdots+m_4=n}
\left(3\sum_{i<j}m_im_j-2\min_{i<j}m_im_j\right).
\]

It equals the fixed-exceptional-pair maximum (B(n)) in our manuscript:
permute the four indices so a pair with minimum product is labelled (1,2).
This equivalence is elementary; it does not establish the missing universal
upper bound.

## The proposed contribution and its limits

[PROOF.md](PROOF.md) proposes an exact integer-weight argument for the
unrestricted two-graph inequality. Its support-reducing transfers would show
that the graph maximum is attained by four types, with one exceptional pair.
Together with the published geometric ingredients, this would establish the
known candidate formula for all (n). The formula and four-cluster lower
construction are not claimed as new.

The residue formula is

\[
a(n)=\left\lfloor\frac{97n^2}{32}\right\rfloor-n+1-\epsilon(n),
\qquad
\epsilon(n)=\mathbf1_{n\bmod16\in\{1,2,8,14,15\}}.
\]

Research priority for the proof is not established. In particular, the
unconfirmed earlier work may include arguments not present in the sources
available here. No author endorsement, external referee acceptance, or
Palomar acceptance is claimed. The formalization status is separately
described in [PALOMAR.md](PALOMAR.md) and the repository README.
