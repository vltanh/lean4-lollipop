# Internal mathematical review

Date: 9 December 2026. Scope: the mathematical argument in `docs/PROOF.md`.
This is an internal independent review, not external refereeing or Lean compilation.

This record preserves the earlier mathematical review. The completed Lean
development now also supplies the direct treatment of degenerate
arrangements and actual geometric attainment described in
[FORMAL_PROOF.md](../docs/FORMAL_PROOF.md). Its full build, 1,436-declaration
proof-library axiom audit, and four-statement Comparator with all configured
kernel checks passed at commit `2eee33f2fd181434b179223fc9eb0ce5d131d0d7` in
[workflow run 48459643346](https://github.com/vltanh/lean4-lollipop/actions/runs/48459643346).
The [verification record](../docs/verification.md) records the observed
outcomes separately from this internal mathematical review.

## Finding

No material mathematical gap was found in the proposed all-n proof. The review
checked the integer transfers, the clique constraints, the geometric pair bounds,
the five-circle bilinear argument, local duplication, and the residue calculation.
The previous session's two review records were read only after the independent
checks; their conclusions agree.

## Simplification incorporated

The proof now optimizes the integer weights on the **fixed original pair** of
graphs. Its feasible set is finite, contains the unit weighting, and every move
changes weights only. Thus no graph-editing or blow-up feasibility argument is
needed by the optimizer.

The connected-component classification in the original Sections 3.2–3.3 is
replaced by a four-vertex argument. If `bc` is an overlap edge and `x` misses both
ends, every neighbor `y` of `x` must meet both `b` and `c`: the other three patterns
are an induced two-edge matching or an induced four-vertex path. Consequently
`N(x)` is contained in both `N(b)` and `N(c)`. Transferring one unit from `x` to the
lighter endpoint strictly improves the objective. Hence no edge-plus-isolated-
vertex occurs, nonadjacency is an equivalence relation, and the overlap graph is
complete multipartite. At most three nonempty parts are possible by K4-freeness.

The edgeless case remains possible when optimizing fixed graphs. It is correctly
included in Section 3.4 as the two-part bound with one part of weight zero; no
comparison with a graph outside the fixed pair's feasible family is made.

## Delicate checks

- The doubled curvatures of the signed direction `(1,1,-1,-1)` are zero for an
  induced path and four for an induced two-edge matching. Integral endpoints
  remove a positive-weight vertex and never create a new support vertex.
- The one-unit gain is `m_x-m_b-1+2(d_m(b)-d_m(x))`, at least
  `m_x+m_c-1 >= 1` after choosing `m_b <= m_c`.
- With three overlap parts, any internal D-edge yields a D-K4. Therefore E is
  complete on the support, which has at most four vertices.
- For a close pair, the potentially problematic six-crossing pattern `(2,1,1)`
  is excluded by the derivative/distance contradiction in Section 6.
- In the five-circle argument, zero coefficients in a dependence cause no issue:
  discard them, split the positive and negative supports, and pair with the
  unweighted sum of the side of size at most two.
- The duplication formula gives exactly four transverse crossings with the
  copied lollipop. Smallness can be chosen separately at each finite induction
  step to preserve all other pairwise crossing counts.
- The parity optimization has period sixteen in the residue correction. The
  cases n=0,1,2 are checked separately, including the unavailable odd candidate
  at n=0.

## Literature and formal scope

The four-lollipop base construction and the reduction from arbitrary arrangements
to generic ones are cited known ingredients; the paper does not pretend to derive
a new coordinate realization of that base arrangement. Paulsen's webpage and
Mahajan–Chopra's 4 June 2026 preprint were checked directly:

- https://math.mp42.de/lollipop/
- https://arxiv.org/html/2606.06064v1

The unrestricted two-graph inequality is the new combinatorial step in this
proposed proof. The formula and lower construction are already in the cited
literature. No absolute priority claim is established by this review.

The review originally required the geometric pair bounds, actual region
counting, and arbitrary-size attainability to be supplied before claiming
the full formal theorem. The completed development proves all these bridges.
Its unrestricted upper bound uses connected components of pair intersections
and compact arc insertion, so it handles coincident circles and overlapping
stems directly. The lower construction has a proved embedded-network Euler
count. No general-position reduction or assumed region identity remains in
the final maximum theorem. The detailed source audit is
[geometry-completion-review.md](geometry-completion-review.md); this review
record itself is not a kernel certificate or external referee report.
