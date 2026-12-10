module

public import Lollipop.GeometryRegionInduction
public import Lollipop.GeometryLollipopInsertion
public import Lollipop.GeometryMaximum

@[expose] public section

/-!
# The unrestricted lollipop region maximum

The upper bound counts actual complementary components and allows every
degeneracy. The lower bound is supplied by explicit Euclidean four-cluster
arrangements. All cardinal finiteness and geometric insertion premises are
proved before this final application.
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

/-- The original all-n Euclidean problem: a universal finite upper bound
and an attaining arrangement, including n=0. -/
theorem hasRegionMaximum (n : ℕ) : HasRegionMaximum n (regionFormula n) := by
  exact ⟨fun A => ⟨finite_regions A, actual_regions_le_formula A⟩,
    exists_arrangement_attaining_regionFormula n⟩

theorem geometricClaim : GeometricClaim := hasRegionMaximum

end Lollipop.Geometry
