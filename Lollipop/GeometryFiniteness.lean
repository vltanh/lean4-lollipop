module

public import Lollipop.GeometryStatement
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components

@[expose] public section

/-!
# Finitely many regions, including degenerate arrangements

The carrier is a Boolean combination of three polynomial sign conditions.
The semialgebraic connected-component theorem therefore establishes actual
topological finiteness for every arrangement, with no general-position or
distinctness assumption.
-/

namespace Lollipop.Geometry

open Set Function

def stemCoordinate (A : Lollipop) (p : Point) : ℝ :=
  (p.1 - A.center.1) * A.direction.1 +
    (p.2 - A.center.2) * A.direction.2

def stemEquation (A : Lollipop) (p : Point) : ℝ :=
  (p.1 - A.center.1) * A.direction.2 -
    (p.2 - A.center.2) * A.direction.1

theorem stemCoordinate_radialPoint (A : Lollipop) (t : ℝ) :
    stemCoordinate A (radialPoint A t) = t := by
  dsimp [stemCoordinate, radialPoint]
  linear_combination t * A.direction_unit

theorem stemEquation_radialPoint (A : Lollipop) (t : ℝ) :
    stemEquation A (radialPoint A t) = 0 := by
  dsimp [stemEquation, radialPoint]
  ring

theorem radialPoint_stemCoordinate (A : Lollipop) (p : Point)
    (hp : stemEquation A p = 0) :
    radialPoint A (stemCoordinate A p) = p := by
  dsimp [stemEquation] at hp
  apply Prod.ext
  · dsimp [radialPoint, stemCoordinate]
    linear_combination (p.1 - A.center.1) * A.direction_unit - A.direction.2 * hp
  · dsimp [radialPoint, stemCoordinate]
    linear_combination (p.2 - A.center.2) * A.direction_unit + A.direction.1 * hp

/-- Elimination of the existential ray parameter, using its unit direction. -/
theorem mem_stem_iff (A : Lollipop) (p : Point) :
    (∃ t : ℝ, A.radius ≤ t ∧ p = radialPoint A t) ↔
      stemEquation A p = 0 ∧ A.radius ≤ stemCoordinate A p := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨stemEquation_radialPoint A t, by simpa only [stemCoordinate_radialPoint]⟩
  · rintro ⟨hp, ht⟩
    exact ⟨stemCoordinate A p, ht, (radialPoint_stemCoordinate A p hp).symm⟩

theorem mem_carrier_iff (A : Lollipop) (p : Point) :
    p ∈ carrier A ↔ sqDist p A.center = A.radius ^ 2 ∨
      (stemEquation A p = 0 ∧ A.radius ≤ stemCoordinate A p) := by
  simp only [carrier, mem_union, mem_setOf_eq, mem_stem_iff]

theorem continuous_sqDist_left (q : Point) : Continuous (fun p => sqDist p q) := by
  unfold sqDist
  fun_prop

theorem continuous_stemCoordinate (A : Lollipop) : Continuous (stemCoordinate A) := by
  unfold stemCoordinate
  fun_prop

theorem continuous_stemEquation (A : Lollipop) : Continuous (stemEquation A) := by
  unfold stemEquation
  fun_prop

theorem isClosed_carrier (A : Lollipop) : IsClosed (carrier A) := by
  have h : carrier A = {p | sqDist p A.center = A.radius ^ 2} ∪
      ({p | stemEquation A p = 0} ∩ {p | A.radius ≤ stemCoordinate A p}) := by
    ext p
    exact mem_carrier_iff A p
  rw [h]
  exact (isClosed_eq (continuous_sqDist_left A.center) continuous_const).union
    ((isClosed_eq (continuous_stemEquation A) continuous_const).inter
      (isClosed_le continuous_const (continuous_stemCoordinate A)))

theorem isClosed_arrangement {n : ℕ} (A : Fin n → Lollipop) :
    IsClosed (arrangement A) :=
  isClosed_iUnion_of_finite fun i => isClosed_carrier (A i)

theorem isOpen_compl_arrangement {n : ℕ} (A : Fin n → Lollipop) :
    IsOpen (arrangement A)ᶜ := (isClosed_arrangement A).isOpen_compl

/-- Coordinates used by the semialgebraic library. -/
def coordinatePoint (x : Fin 2 → ℝ) : Point := (x 0, x 1)

theorem isSemialgebraic_carrier_coordinates (A : Lollipop) :
    TauCeti.IsSemialgebraic {x : Fin 2 → ℝ | coordinatePoint x ∈ carrier A} := by
  let p : MvPolynomial (Fin 2) ℝ :=
    (MvPolynomial.X 0 - MvPolynomial.C A.center.1) ^ 2 +
    (MvPolynomial.X 1 - MvPolynomial.C A.center.2) ^ 2 -
      MvPolynomial.C (A.radius ^ 2)
  let q : MvPolynomial (Fin 2) ℝ :=
    (MvPolynomial.X 0 - MvPolynomial.C A.center.1) * MvPolynomial.C A.direction.2 -
    (MvPolynomial.X 1 - MvPolynomial.C A.center.2) * MvPolynomial.C A.direction.1
  let r : MvPolynomial (Fin 2) ℝ :=
    (MvPolynomial.X 0 - MvPolynomial.C A.center.1) * MvPolynomial.C A.direction.1 +
    (MvPolynomial.X 1 - MvPolynomial.C A.center.2) * MvPolynomial.C A.direction.2 -
      MvPolynomial.C A.radius
  have h := (TauCeti.isSemialgebraic_eval_eq_zero p).union
    ((TauCeti.isSemialgebraic_eval_eq_zero q).inter
      (TauCeti.isSemialgebraic_eval_nonneg r))
  convert h using 1
  ext x
  simp only [mem_carrier_iff, mem_union, mem_inter_iff, mem_setOf_eq]
  simp [p, q, r, coordinatePoint, sqDist, stemEquation, stemCoordinate,
    sub_eq_zero, sub_nonneg]

theorem isSemialgebraic_complement_coordinates {n : ℕ} (A : Fin n → Lollipop) :
    TauCeti.IsSemialgebraic {x : Fin 2 → ℝ | coordinatePoint x ∉ arrangement A} := by
  have h := (TauCeti.IsSemialgebraic.iUnion
    (fun i : Fin n => isSemialgebraic_carrier_coordinates (A i))).compl
  convert h using 1
  ext x
  simp [arrangement]

/-- A finite family of component carriers gives a finite quotient of actual
connected components. This lemma is independent of semialgebraic geometry. -/
theorem finite_components_of_finite_component_carriers {X : Type*}
    [TopologicalSpace X] {s : Set X}
    (hs : (connectedComponentIn s '' s).Finite) :
    Finite (ConnectedComponents s) := by
  have hr : range (ConnectedComponents.carrierIn (s := s)) =
      connectedComponentIn s '' s := by
    ext C
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact ⟨x.val, x.property, (ConnectedComponents.carrierIn_mk x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ConnectedComponents.mk ⟨x, hx⟩, ConnectedComponents.carrierIn_mk _⟩
  exact (Set.finite_range_iff ConnectedComponents.carrierIn_injective).mp (hr.symm ▸ hs)

noncomputable def complementCoordinates {n : ℕ} (A : Fin n → Lollipop) :
    ↥((arrangement A)ᶜ) ≃ₜ
      {x : Fin 2 → ℝ | coordinatePoint x ∉ arrangement A} where
  toFun p := ⟨![p.val.1, p.val.2], p.property⟩
  invFun p := ⟨coordinatePoint p.val, p.property⟩
  left_inv p := by cases p; rfl
  right_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((continuous_apply 0).comp continuous_subtype_val).prodMk
      ((continuous_apply 1).comp continuous_subtype_val)

/-- Finiteness for the original unrestricted Euclidean arrangement, including
coincident circles, overlapping rays, tangencies, and multiple intersections. -/
theorem finite_regions {n : ℕ} (A : Fin n → Lollipop) : Finite (Regions A) := by
  let s : Set (Fin 2 → ℝ) := {x | coordinatePoint x ∉ arrangement A}
  haveI : Finite (ConnectedComponents s) :=
    finite_components_of_finite_component_carriers
      (isSemialgebraic_complement_coordinates A).finite_image_connectedComponentIn
  let e := complementCoordinates A
  let f : Regions A → ConnectedComponents s := e.continuous.connectedComponentsMap
  let g : ConnectedComponents s → Regions A := e.symm.continuous.connectedComponentsMap
  have hgf : LeftInverse g f := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
    rw [e.symm_apply_apply]
  exact Finite.of_injective f hgf.injective

theorem actual_regions_zero (A : Fin 0 → Lollipop) : Nat.card (Regions A) = 1 := by
  have ha : arrangement A = ∅ := by
    ext q
    simp [arrangement]
  change Nat.card (ConnectedComponents (↥((arrangement A)ᶜ))) = 1
  rw [ha, Set.compl_empty]
  haveI : ConnectedSpace (↥(Set.univ : Set Point)) :=
    isConnected_iff_connectedSpace.mp isConnected_univ
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

end Lollipop.Geometry
