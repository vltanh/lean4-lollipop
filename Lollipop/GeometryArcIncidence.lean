module

public import Lollipop.GeometryArcNetwork
public import Lollipop.GeometryCrossingAdditivity

@[expose] public section

noncomputable section

/-!
# Arc multiplicity at a geometric point

An ordinary point on a lollipop lies on one initial arc, its antipode lies
on two, and its anchor lies on three. The common infinity vertex lies on
one ray arc per lollipop. These are counts of actual path images.
-/

namespace Lollipop.Geometry

open Set Function Lollipop.PlaneTopology
open scoped BigOperators Classical unitInterval

theorem sum_indicator_eq_natCard {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (∑ a, if P a then 1 else 0) = Nat.card {a : α // P a} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter]

theorem indicator_add_union_inter (P Q : Prop) :
    (if P then 1 else 0) + (if Q then 1 else 0) =
      (if P ∨ Q then 1 else 0) + (if P ∧ Q then 1 else 0) := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem anchor_ne_antipode (A : Lollipop) :
    radialPoint A A.radius ≠ radialPoint A (-A.radius) := by
  intro h
  have hr := radialPoint_injective A h
  linarith [A.radius_pos]

theorem three_primitive_indicators (A : Lollipop) (q : Point) :
    (if q ∈ range (semicirclePoint A 1) then 1 else 0) +
      (if q ∈ range (semicirclePoint A (-1)) then 1 else 0) +
      (if q ∈ stem A then 1 else 0) =
      (if q ∈ carrier A then 1 else 0) +
        2 * (if q = radialPoint A A.radius then 1 else 0) +
        (if q = radialPoint A (-A.radius) then 1 else 0) := by
  classical
  have hcircle := indicator_add_union_inter
    (q ∈ range (semicirclePoint A 1)) (q ∈ range (semicirclePoint A (-1)))
  have hu : (q ∈ range (semicirclePoint A 1) ∨
      q ∈ range (semicirclePoint A (-1))) ↔ q ∈ circle A := by
    rw [circle_eq_semicircle_ranges]
    rfl
  have hi : (q ∈ range (semicirclePoint A 1) ∧
      q ∈ range (semicirclePoint A (-1))) ↔
      q = radialPoint A A.radius ∨ q = radialPoint A (-A.radius) := by
    change q ∈ (range (semicirclePoint A 1) ∩ range (semicirclePoint A (-1))) ↔ _
    rw [semicircle_ranges_inter]
    rfl
  simp only [hu, hi] at hcircle
  have hpair :
      (if q = radialPoint A A.radius ∨ q = radialPoint A (-A.radius) then 1 else 0) =
        (if q = radialPoint A A.radius then 1 else 0) +
        (if q = radialPoint A (-A.radius) then 1 else 0) := by
    by_cases ha : q = radialPoint A A.radius
    · have hb : q ≠ radialPoint A (-A.radius) := by
        rw [ha]
        exact anchor_ne_antipode A
      simp [ha, hb, anchor_ne_antipode A]
    · by_cases hb : q = radialPoint A (-A.radius) <;>
        simp [ha, hb, (anchor_ne_antipode A).symm]
  rw [hpair] at hcircle
  have hcarrier := indicator_add_union_inter (q ∈ circle A) (q ∈ stem A)
  have hc : (q ∈ circle A ∨ q ∈ stem A) ↔ q ∈ carrier A := Iff.rfl
  have ha : (q ∈ circle A ∧ q ∈ stem A) ↔ q = radialPoint A A.radius := by
    change q ∈ circle A ∩ stem A ↔ _
    rw [circle_inter_stem]
    rfl
  simp only [hc, ha] at hcarrier
  omega

theorem invertPoint_ne_zero (p : ℂ) (q : Point) (hq : pointComplex q ≠ p) :
    invertPoint p q ≠ 0 :=
  inv_ne_zero (sub_ne_zero.mpr hq)

theorem arc_indicators_at_inverted_point {n : ℕ} (A : Fin n → Lollipop)
    (p : ℂ) (hp : p ∉ complexArrangement A) (i : Fin n) (q : Point)
    (hq : pointComplex q ≠ p) :
    (∑ j : Fin 3, if invertPoint p q ∈ range (arcFamilyPath A p hp (i, j)) then 1 else 0) =
      (if q ∈ carrier (A i) then 1 else 0) +
        2 * (if q = radialPoint (A i) (A i).radius then 1 else 0) +
        (if q = radialPoint (A i) (-(A i).radius) then 1 else 0) := by
  classical
  have h₀ : invertPoint p q ∈ range (arcFamilyPath A p hp (i, 0)) ↔
      q ∈ range (semicirclePoint (A i) 1) := by
    rw [arcFamilyPath_range_zero, (invertPoint_injective p).mem_set_image]
  have h₁ : invertPoint p q ∈ range (arcFamilyPath A p hp (i, 1)) ↔
      q ∈ range (semicirclePoint (A i) (-1)) := by
    rw [arcFamilyPath_range_one, (invertPoint_injective p).mem_set_image]
  have h₂ : invertPoint p q ∈ range (arcFamilyPath A p hp (i, 2)) ↔ q ∈ stem (A i) := by
    rw [arcFamilyPath_range_two]
    simp only [mem_insert_iff, (invertPoint_injective p).mem_set_image,
      invertPoint_ne_zero p q hq, false_or]
  rw [Fin.sum_univ_three]
  simp only [h₀, h₁, h₂]
  exact three_primitive_indicators (A i) q

theorem compactified_arc_multiplicity {n : ℕ} (A : Fin n → Lollipop)
    (p : ℂ) (hp : p ∉ complexArrangement A) (q : Point) (hq : pointComplex q ≠ p) :
    Nat.card {e : Fin n × Fin 3 //
      invertPoint p q ∈ range ((compactifiedArcFamily A p hp).arc e)} =
      Nat.card {i : Fin n // q ∈ carrier (A i)} +
        2 * Nat.card {i : Fin n // q = radialPoint (A i) (A i).radius} +
        Nat.card {i : Fin n // q = radialPoint (A i) (-(A i).radius)} := by
  classical
  change Nat.card {e : Fin n × Fin 3 //
    invertPoint p q ∈ range (arcFamilyPath A p hp e)} = _
  rw [← sum_indicator_eq_natCard]
  rw [Fintype.sum_prod_type]
  simp_rw [arc_indicators_at_inverted_point A p hp _ q hq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_indicator_eq_natCard (fun i : Fin n => q ∈ carrier (A i)),
    sum_indicator_eq_natCard (fun i : Fin n => q = radialPoint (A i) (A i).radius),
    sum_indicator_eq_natCard (fun i : Fin n => q = radialPoint (A i) (-(A i).radius))]

theorem zero_notMem_semicircle_arc {n : ℕ} (A : Fin n → Lollipop)
    (p : ℂ) (hp : p ∉ complexArrangement A) (i : Fin n) (j : Fin 3) (hj : j ≠ 2) :
    0 ∉ range (arcFamilyPath A p hp (i, j)) := by
  have hp' := notMem_complexCarrier_of_notMem_arrangement A p hp i
  have hzero (sign : ℝ) (hsign : sign ^ 2 = 1) :
      0 ∉ invertPoint p '' range (semicirclePoint (A i) sign) := by
    rintro ⟨q, ⟨t, ht⟩, hq⟩
    have hqp : pointComplex q = p := sub_eq_zero.mp (inv_eq_zero.mp hq)
    exact hp' ⟨q, Or.inl (ht ▸ semicirclePoint_mem_circle (A i) hsign t), hqp⟩
  fin_cases j
  · change (0 : ℂ) ∉ range (arcFamilyPath A p hp (i, 0))
    rw [arcFamilyPath_range_zero A p hp i]
    exact hzero 1 (by norm_num)
  · change (0 : ℂ) ∉ range (arcFamilyPath A p hp (i, 1))
    rw [arcFamilyPath_range_one A p hp i]
    exact hzero (-1) (by norm_num)
  · exact (hj rfl).elim

theorem compactified_arc_multiplicity_zero {n : ℕ} (A : Fin n → Lollipop)
    (p : ℂ) (hp : p ∉ complexArrangement A) :
    Nat.card {e : Fin n × Fin 3 //
      (0 : ℂ) ∈ range ((compactifiedArcFamily A p hp).arc e)} = n := by
  classical
  change Nat.card {e : Fin n × Fin 3 //
    (0 : ℂ) ∈ range (arcFamilyPath A p hp e)} = n
  rw [← sum_indicator_eq_natCard, Fintype.sum_prod_type]
  have hsum (i : Fin n) :
      (∑ j : Fin 3, if (0 : ℂ) ∈ range (arcFamilyPath A p hp (i, j))
        then 1 else 0) = 1 := by
    rw [Fin.sum_univ_three]
    have h₀ := zero_notMem_semicircle_arc A p hp i 0 (by decide)
    have h₁ := zero_notMem_semicircle_arc A p hp i 1 (by decide)
    have h₂ : (0 : ℂ) ∈ range (arcFamilyPath A p hp (i, 2)) := by
      rw [arcFamilyPath_range_two]
      exact Or.inl rfl
    simp only [h₀, h₁, h₂, if_false, if_true, Nat.zero_add]
  simp_rw [hsum]
  simp

end Lollipop.Geometry
