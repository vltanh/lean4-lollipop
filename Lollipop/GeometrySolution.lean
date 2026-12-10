module

public import Lollipop.GeometryUpperBound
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

/-- The original all-n Euclidean problem: a universal finite upper bound
and an attaining arrangement, including n=0. -/
theorem hasRegionMaximum (n : ℕ) : HasRegionMaximum n (regionFormula n) := by
  exact ⟨fun A => ⟨finite_regions A, actual_regions_le_formula A⟩,
    exists_arrangement_attaining_regionFormula n⟩

theorem geometricClaim : GeometricClaim := hasRegionMaximum

end Lollipop.Geometry
