module

public import Lollipop.GeometryArcPaths
public import Lollipop.GeometryOutside
public import Lollipop.PlaneArcFamily

@[expose] public section

noncomputable section

/-!
# The actual three-arc family for a lollipop arrangement

Each index contributes its two inverted semicircles and its inverted
outward ray. All ray arcs start at the common new vertex `0`.
-/

namespace Lollipop.Geometry

open Set Function Lollipop.PlaneTopology
open scoped Classical unitInterval

def invertPoint (p : ℂ) (q : Point) : ℂ := (pointComplex q - p)⁻¹

theorem invertPoint_injective (p : ℂ) : Injective (invertPoint p) := by
  intro x y h
  exact pointComplex.injective (sub_left_injective (inv_injective h))

def complexArrangement {n : ℕ} (A : Fin n → Lollipop) : Set ℂ :=
  pointComplex '' arrangement A

theorem notMem_complexCarrier_of_notMem_arrangement {n : ℕ}
    (A : Fin n → Lollipop) (p : ℂ) (hp : p ∉ complexArrangement A) (i : Fin n) :
    p ∉ complexCarrier (A i) := by
  rintro ⟨q, hq, hqp⟩
  exact hp ⟨q, mem_iUnion.mpr ⟨i, hq⟩, hqp⟩

def arcFamilySource {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (k : Fin n × Fin 3) : ℂ :=
  if k.2 = 2 then 0 else invertPoint p (radialPoint (A k.1) (A k.1).radius)

def arcFamilyTarget {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (k : Fin n × Fin 3) : ℂ :=
  if k.2 = 2 then invertPoint p (radialPoint (A k.1) (A k.1).radius)
  else invertPoint p (radialPoint (A k.1) (-(A k.1).radius))

def arcFamilyPath {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (hp : p ∉ complexArrangement A) (k : Fin n × Fin 3) :
    Path (arcFamilySource A p k) (arcFamilyTarget A p k) := by
  rcases k with ⟨i, j⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · exact invertedSemicirclePath (A i) p
      (notMem_complexCarrier_of_notMem_arrangement A p hp i) 1 (by norm_num)
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact invertedSemicirclePath (A i) p
        (notMem_complexCarrier_of_notMem_arrangement A p hp i) (-1) (by norm_num)
    · refine Fin.cases ?_ (fun j => Fin.elim0 j) j
      exact invertedRayPath (A i) p
        (notMem_complexCarrier_of_notMem_arrangement A p hp i)

theorem arcFamilyPath_injective {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (hp : p ∉ complexArrangement A) (k : Fin n × Fin 3) :
    Injective (arcFamilyPath A p hp k) := by
  rcases k with ⟨i, j⟩
  fin_cases j
  · exact invertedSemicirclePath_injective (A i) p
      (notMem_complexCarrier_of_notMem_arrangement A p hp i) 1 (by norm_num)
  · exact invertedSemicirclePath_injective (A i) p
      (notMem_complexCarrier_of_notMem_arrangement A p hp i) (-1) (by norm_num)
  · exact invertedRayPath_injective (A i) p
      (notMem_complexCarrier_of_notMem_arrangement A p hp i)

def compactifiedArcFamily {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (hp : p ∉ complexArrangement A) : ArcFamily (Fin n × Fin 3) where
  source := arcFamilySource A p
  target := arcFamilyTarget A p
  arc := arcFamilyPath A p hp
  injective := arcFamilyPath_injective A p hp

theorem arcFamilyPath_range_zero {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (hp : p ∉ complexArrangement A) (i : Fin n) :
    range (arcFamilyPath A p hp (i, 0)) =
      invertPoint p '' range (semicirclePoint (A i) 1) := by
  exact Set.range_comp (invertPoint p) (semicirclePoint (A i) 1)

theorem arcFamilyPath_range_one {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (hp : p ∉ complexArrangement A) (i : Fin n) :
    range (arcFamilyPath A p hp (i, 1)) =
      invertPoint p '' range (semicirclePoint (A i) (-1)) := by
  exact Set.range_comp (invertPoint p) (semicirclePoint (A i) (-1))

theorem arcFamilyPath_range_two {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (hp : p ∉ complexArrangement A) (i : Fin n) :
    range (arcFamilyPath A p hp (i, 2)) = insert 0 (invertPoint p '' stem (A i)) :=
  invertedRayPath_range (A i) p (notMem_complexCarrier_of_notMem_arrangement A p hp i)

theorem three_arc_ranges {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (hp : p ∉ complexArrangement A) (i : Fin n) :
    (range (arcFamilyPath A p hp (i, 0)) ∪ range (arcFamilyPath A p hp (i, 1))) ∪
      range (arcFamilyPath A p hp (i, 2)) = insert 0 (invertPoint p '' carrier (A i)) := by
  rw [arcFamilyPath_range_zero, arcFamilyPath_range_one, arcFamilyPath_range_two,
    ← image_union, ← circle_eq_semicircle_ranges]
  change (invertPoint p '' circle (A i)) ∪ insert 0 (invertPoint p '' stem (A i)) =
    insert 0 (invertPoint p '' (circle (A i) ∪ stem (A i)))
  rw [image_union]
  ext z
  simp only [mem_union, mem_insert_iff]
  tauto

theorem compactifiedArcFamily_support {n : ℕ} (hn : 0 < n)
    (A : Fin n → Lollipop) (p : ℂ) (hp : p ∉ complexArrangement A) :
    (compactifiedArcFamily A p hp).support = invertedSet p (complexArrangement A) := by
  have hgroup : (compactifiedArcFamily A p hp).support =
      ⋃ i, insert 0 (invertPoint p '' carrier (A i)) := by
    ext z
    simp only [ArcFamily.support, mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨i, j, hj⟩
      refine ⟨i, ?_⟩
      rw [← three_arc_ranges A p hp i]
      fin_cases j
      · exact Or.inl (Or.inl hj)
      · exact Or.inl (Or.inr hj)
      · exact Or.inr hj
    · rintro ⟨i, hi⟩
      rw [← three_arc_ranges A p hp i] at hi
      rcases hi with (h | h) | h
      · exact ⟨i, 0, h⟩
      · exact ⟨i, 1, h⟩
      · exact ⟨i, 2, h⟩
  rw [hgroup]
  ext z
  simp only [invertedSet, complexArrangement, mem_iUnion, mem_insert_iff, mem_image]
  constructor
  · rintro ⟨i, hz | ⟨q, hq, hqz⟩⟩
    · exact Or.inl hz
    · exact Or.inr ⟨pointComplex q, ⟨q, mem_iUnion.mpr ⟨i, hq⟩, rfl⟩, hqz⟩
  · rintro (hz | ⟨w, ⟨q, hq, hqw⟩, hwz⟩)
    · exact ⟨⟨0, hn⟩, Or.inl hz⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      refine ⟨i, Or.inr ⟨q, hi, ?_⟩⟩
      change (pointComplex q - p)⁻¹ = z
      rw [hqw]
      exact hwz

theorem compactifiedArcFamily_support_points {n : ℕ} (hn : 0 < n)
    (A : Fin n → Lollipop) (p : ℂ) (hp : p ∉ complexArrangement A) :
    (compactifiedArcFamily A p hp).support = insert 0 (invertPoint p '' arrangement A) := by
  rw [compactifiedArcFamily_support hn A p hp]
  simp only [invertedSet, complexArrangement, image_image]
  rfl

noncomputable def arrangementComplementComplex {n : ℕ} (A : Fin n → Lollipop) :
    ↥((arrangement A)ᶜ) ≃ₜ ↥((complexArrangement A)ᶜ) where
  toFun q := ⟨pointComplex q.val, by
    rintro ⟨w, hw, hwq⟩
    have hwq' : w = q.val := pointComplex.injective hwq
    exact q.property (hwq' ▸ hw)⟩
  invFun z := ⟨pointComplex.symm z.val, by
    intro hz
    exact z.property ⟨pointComplex.symm z.val, hz, pointComplex.apply_symm_apply z.val⟩⟩
  left_inv q := Subtype.ext (pointComplex.symm_apply_apply q.val)
  right_inv z := Subtype.ext (pointComplex.apply_symm_apply z.val)
  continuous_toFun := (pointComplex.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (pointComplex.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem exists_point_notMem_complexArrangement {n : ℕ} (A : Fin n → Lollipop) :
    ∃ p : ℂ, p ∉ complexArrangement A := by
  obtain ⟨q, hq⟩ := exists_point_notMem_arrangement A
  refine ⟨pointComplex q, ?_⟩
  rintro ⟨w, hw, hwq⟩
  exact hq (pointComplex.injective hwq ▸ hw)

end Lollipop.Geometry
