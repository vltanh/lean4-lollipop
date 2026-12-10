# Geometric completion: source review

## Scope and status

This internal agent review examines the written proof path through
`Lollipop.Geometry.geometricClaim` and
`LollipopChallenge.regionFormula_isEuclideanMaximum`. It is a review of
source statements, dependencies, and mathematical assumptions. It does not
certify compilation, an axiom audit, Comparator acceptance, independent
kernel checking, external refereeing, or Palomar registration. Verification
results for recorded revisions are maintained in
[VERIFICATION.md](../docs/VERIFICATION.md).

## Statement alignment

The Challenge defines Euclidean lollipops directly from unrestricted real
centers, positive radii, and unit directions. It counts the actual connected
components of the complementary subspace. Its maximum proposition requires
finiteness and an upper bound for every `Fin n` family, together with an
actual attaining family. It includes `n = 0` and all geometric degeneracies.
The Solution repeats the ordinary definitions and converts coordinate data
to and from the proof-library model without changing the carriers.

No field defines a region count to equal the candidate formula. No
general-position restriction, finite-intersection restriction, Euler
identity, crossing bound, or realizability condition survives in the final
geometric theorem's premises.

## Assumptions traced through the upper bound

- The pair allowance counts actual connected components. Finite circle and
  ray intersections are proved algebraically; an overlapping pair of stems
  is convex, and a coincident circle is connected. This covers intersections
  with infinitely many points.
- The closed external circle condition includes tangency. Its `K5`-free
  obstruction is proved, so the unrestricted two-graph bound remains
  applicable at the boundary.
- Inversion is applied about a point outside the arrangement. The point's
  existence, the compactified carriers, and the correspondence between
  actual region types are supplied by proofs.
- Compactification contributes the shared point at infinity once per
  insertion. It is not charged separately for every pair of carriers.
- Intersections with the inserted ray have finitely many components because
  circle hits are finite and stem overlaps are convex. A coincident old
  circle contains the whole inserted semicircle; otherwise its intersections
  with the old arrangement are finite. Thus each arc-insertion finiteness
  premise is established for arbitrary arrangements.
- A compact subset of the path parameter interval with finitely many
  components is represented by its actual disjoint ordered closed component
  intervals. The gaps supply the arc-insertion bound. Endpoint gluing is
  controlled by an incidence graph of actual connected components.
- The induction's local insertion hypothesis is discharged in
  `GeometryUpperBound` by the proved compactified-lollipop insertion theorem.
  It is not an assumption of the final maximum result.

## Attainment and exact counting

The lower construction supplies actual real lollipops, exact pair counts,
and the absence of triple carrier points. Its finite-intersection region
identity is derived from an embedded arc network. It does not require
transversality: tangencies and shared attachment points are still ordinary
network vertices, and all rays share the compactification point. The
construction is combined with an attaining integer quartet for every
natural `n`.

## Source scan and verification record

A scan of the repository's proof sources found no `sorry`, `admit`, custom `axiom`,
`native_decide`, `unsafe`, or `implemented_by` proof declarations. The four
deliberate `sorry` placeholders occur only in the independent Challenge,
which the Solution does not import. This textual scan is weaker than an
axiom audit of compiled declarations.

The review found no unproved geometric or topological premise hidden in the
final statement. Separately, the complete Lean build, the 1,436-declaration
proof-library axiom audit, and the four-statement Comparator with
`--paranoid` passed at commit `2eee33f2fd181434b179223fc9eb0ce5d131d0d7` in
[workflow run 48459643346](https://github.com/vltanh/lean4-lollipop/actions/runs/48459643346).
Lean default, Lean paranoid, Lean4Lean, NanoDa, con-leche, and con-ron
accepted the exported solution. These observed results belong to the
[verification record](../docs/VERIFICATION.md), rather than this internal
source review.
