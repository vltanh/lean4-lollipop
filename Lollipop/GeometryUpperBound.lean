module

public import Lollipop.GeometryRegionInduction
public import Lollipop.GeometryLollipopInsertion

@[expose] public section

/-!
# The unrestricted geometric upper bound

The local insertion theorem is applied to every finite Euclidean arrangement.
The result has no position or finite-intersection hypotheses and is independent
of the Euler counting argument used for attainment.
-/

namespace Lollipop.Geometry

open Set

theorem actual_regions_le_totalPairComponents {n : ℕ} (A : Fin n → Lollipop) :
    Nat.card (Regions A) ≤ n + 1 + totalPairComponents A := by
  apply actual_regions_le_totalPairComponents_of_insertion _ A
  intro K hK _hConnected hzero X p hp hfinite _hwhole hr ha hb
  letI := hfinite
  letI := hr
  letI := ha
  letI := hb
  exact (compactified_lollipop_insertion_le_components K hK hzero X p hp).2

/-- The region bound has no position, distinctness, or finite-intersection
hypothesis. Coincident circles and overlapping stems are included. -/
theorem actual_regions_le_formula {n : ℕ} (A : Fin n → Lollipop) :
    Nat.card (Regions A) ≤ regionFormula n := by
  have hr := actual_regions_le_totalPairComponents A
  have hp := totalPairComponents_le A
  have hf := _root_.Lollipop.region_allowance_eq_formula n
  change Nat.card (Regions A) ≤ _root_.Lollipop.regionFormula n
  omega

end Lollipop.Geometry
