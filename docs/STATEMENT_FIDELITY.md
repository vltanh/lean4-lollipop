# Statement and proof fidelity

## The original geometric question

The manuscript concerns the greatest number of connected complementary
regions of arbitrary circles with outward radial rays in the real plane.
Centers, positive radii, directions, degeneracies, and the number of
lollipops are unrestricted. `Lollipop/GeometryStatement.lean` supplies a
literal real-plane model and the proposition `Lollipop.Geometry.GeometricClaim`.
It includes finiteness of the region type, an upper bound for every
arrangement, and an arrangement attaining the candidate value.

**That proposition is not yet a proved Lean theorem.** In particular, defining
it does not count as formalizing its proof.

## The selected formal statements

The Palomar package selects the combinatorial theorem in Section 3,
the arithmetic theorem in Section 5 of `PROOF.md`, and their attaining
graph construction:

1. `LollipopChallenge.twoGraph_bound`, supplied by `Lollipop.twoGraph_bound`:
   for arbitrary finite ordinary simple graphs,
   K4-freeness of D and K5-freeness of E imply the exact bound on
   `|D| + |E| + |D ∩ E|`.
2. `LollipopChallenge.graphBound_isGreatest`, supplied by
   `Lollipop.graphBound_isGreatest`: the explicit four-cluster polynomial
   has the claimed greatest value over all nonnegative integer weights
   summing to n, for every natural n.
3. `LollipopChallenge.graphBound_isGreatest_graphs`, supplied by
   `Lollipop.graphBound_isGreatest_graphs`: the formula is the greatest
   combined edge score of actual `K4`-free/`K5`-free graph pairs on `Fin n`,
   with an attaining pair for every natural n, including zero. Its proof
   expands the integer quartet into independent vertex clusters.

These statements contain neither the target inequality as a hypothesis nor
an artificial admissibility condition encoding the answer. Graph edges are
standard Mathlib adjacency, and the score is an actual edge count. The
weighted theorem allows every nonnegative integral weighting and has no
size cutoff.

The graph-attainment source has been added. Its compilation and checker
results are pending and must be read from the verification record.

The source proof and Lean development use the same support-minimizing
integer optimization. The Lean arithmetic uses the sum-of-squares identity
and an explicit 16-residue attaining table. The manuscript's nearest-parity
argument is an equivalent evaluation of the same finite integer maximum.

## Geometry sources and remaining bridges

`GeometryStatement.lean` includes the ray--circle quadratic identity,
finiteness and the bound of two on actual ray--circle intersections, and the
separation inequality forced by two outward hits. These declarations compiled
in [development CI run 5](https://github.com/vltanh/lean4-lollipop/actions/runs/48434142429);
the whole-project and independent checks are still
tracked separately.

New sources `GeometryStemObstruction`, `GeometryObstructions`,
`GeometryCircleVectors`, and `GeometryCircleObstruction` give proposed formal
proofs of the four-stem and five-circle obstructions using actual directions,
centers, and radii. `GeometryGraphBound` then bounds the score of their two
graphs for every finite lollipop family. These additions are awaiting
compilation and verification. They are not selected Comparator statements.

To promote the graph formalization to an unconditional formal theorem about
the original geometric problem, the following must be proved in Lean:

- Verification of the newly written four-stem and five-circle obstruction
  modules and their graph-score application.
- The complete geometric pair-crossing bound relating actual intersections
  to the stem and circle graph indicators.
- A general-position reduction valid for the extremal region question.
- Finiteness and the Euler identity `regions = crossings + n + 1`.
- The geometric four-lollipop base realization, preservation under small
  perturbations, and attainment for every finite set of cluster sizes.

The manuscript discusses these ingredients and cites their prior sources.
The outstanding assertions are not axioms of the formal library, are not
hidden in a structure's fields, and are not claimed as kernel-checked facts.

Thus the selected graph package matches its stated source sections. Relative
to the full Euclidean solution requested for the project, formalization is
still incomplete until these bridges are supplied. Palomar preparation of
the graph result does not certify the whole geometric claim.

## Verification terminology

“Proof source written,” “Lean compiled,” “axioms audited,” “independent kernel
checked,” “Comparator passed,” and “Palomar registered” are distinct claims.
Only outcomes actually observed for a recorded revision belong in the
verification report. Internal AI mathematical review is not external
refereeing or formal verification.
