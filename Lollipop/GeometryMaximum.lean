module

public import Lollipop.GeometryRegionCount
public import Lollipop.GeometryAttainment
public import Lollipop.GeometryFiniteTotalCrossings

@[expose] public section

/-!
# The attained Euclidean region number

The construction attains the stated number of actual connected components for
every natural number of lollipops, including zero. The accompanying upper bound
allows all finite pair intersections, including tangencies and triple points.
-/

namespace Lollipop.Geometry

/-- Every arrangement with finite pair intersections satisfies the claimed
upper bound for the actual connected components of its complement. -/
theorem actual_regions_le_formula_of_finite_intersections {n : ℕ}
    (A : Fin n → Lollipop)
    (hfinite : ∀ i j, i ≠ j → (carrier (A i) ∩ carrier (A j)).Finite) :
    Nat.card (Regions A) ≤ regionFormula n := by
  have hregions := actual_regions_le_totalCrossings_all A hfinite
  have hcross := finite_totalCrossings_le A hfinite
  have hformula := _root_.Lollipop.region_allowance_eq_formula n
  change Nat.card (Regions A) ≤ _root_.Lollipop.regionFormula n
  omega

/-- Actual finite Euclidean arrangements attain the stated quasipolynomial
for every natural input. -/
theorem exists_arrangement_attaining_regionFormula (n : ℕ) :
    ∃ A : Fin n → Lollipop, Finite (Regions A) ∧
      Nat.card (Regions A) = regionFormula n := by
  obtain ⟨A, htriple, _hanti, _hanchor, hfinite, hcross⟩ :=
    exists_arrangement_attaining_crossing_allowance n
  refine ⟨A, finite_regions A, ?_⟩
  have hregions := actual_regions_eq_totalCrossings_all A hfinite htriple
  have hformula := _root_.Lollipop.region_allowance_eq_formula n
  change Nat.card (Regions A) = _root_.Lollipop.regionFormula n
  omega

end Lollipop.Geometry
