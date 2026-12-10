module

public import Lollipop.PlaneLollipopInsertion
public import Lollipop.GeometryCompactifiedSets
public import Lollipop.GeometryArcIntersections

@[expose] public section

noncomputable section

/-!
# The unrestricted geometric insertion inequality

Coincident circles and shared ray segments are allowed. The finite component
premises concern the three actual arc intersections; finite arrangements
satisfy them by the geometric intersection-finiteness lemmas.
-/

namespace Lollipop.Geometry

open Set Function Lollipop.PlaneTopology
open scoped Classical unitInterval

theorem compactified_lollipop_insertion_le_components (K : Set ℂ)
    [Finite (ConnectedComponents (↥(Kᶜ)))] (hK : IsCompact K) (hzero : (0 : ℂ) ∈ K)
    (X : Lollipop) (p : ℂ) (hp : p ∉ complexCarrier X)
    [Finite (ConnectedComponents (↥(K ∩ range (invertedRayPath X p hp))))]
    [Finite (ConnectedComponents (↥(K ∩
      range (invertedSemicirclePath X p hp 1 (by norm_num)))))]
    [Finite (ConnectedComponents (↥(K ∩
      range (invertedSemicirclePath X p hp (-1) (by norm_num)))))] :
    Finite (ConnectedComponents (↥((K ∪ compactifiedPointSet p (carrier X))ᶜ))) ∧
      Nat.card (ConnectedComponents (↥((K ∪ compactifiedPointSet p (carrier X))ᶜ))) ≤
        Nat.card (ConnectedComponents (↥(Kᶜ))) +
          Nat.card (ConnectedComponents (↥(K ∩ compactifiedPointSet p (carrier X)))) := by
  let δ := invertedRayPath X p hp
  let α := invertedSemicirclePath X p hp 1 (by norm_num)
  let β := invertedSemicirclePath X p hp (-1) (by norm_num)
  have hαrange : range α = invertPoint p '' range (semicirclePoint X 1) :=
    Set.range_comp (invertPoint p) (semicirclePoint X 1)
  have hβrange : range β = invertPoint p '' range (semicirclePoint X (-1)) :=
    Set.range_comp (invertPoint p) (semicirclePoint X (-1))
  have hδrange : range δ = insert 0 (invertPoint p '' stem X) :=
    invertedRayPath_range X p hp
  have hcircle : range α ∪ range β = invertPoint p '' circle X := by
    rw [hαrange, hβrange, ← image_union, ← circle_eq_semicircle_ranges]
  have hcycle : range α ∩ range β =
      {invertPoint p (radialPoint X X.radius), invertPoint p (radialPoint X (-X.radius))} := by
    rw [hαrange, hβrange, ← Set.image_inter (invertPoint_injective p),
      semicircle_ranges_inter, Set.image_pair]
  have hzeroCircle : (0 : ℂ) ∉ invertPoint p '' circle X := by
    rintro ⟨q, hq, hqzero⟩
    exact hp ⟨q, Or.inl hq, sub_eq_zero.mp (inv_eq_zero.mp hqzero)⟩
  have htail : range δ ∩ (range α ∪ range β) =
      {invertPoint p (radialPoint X X.radius)} := by
    rw [hδrange, hcircle]
    ext z
    constructor
    · rintro ⟨hz | hz, hc⟩
      · exact (hzeroCircle (hz ▸ hc)).elim
      · have hi : z ∈ invertPoint p '' (circle X ∩ stem X) := by
          rw [Set.image_inter (invertPoint_injective p)]
          exact ⟨hc, hz⟩
        rw [circle_inter_stem] at hi
        obtain ⟨q, hq, hqz⟩ := hi
        change q = radialPoint X X.radius at hq
        change z = invertPoint p (radialPoint X X.radius)
        rw [hq] at hqz
        exact hqz.symm
    · intro hz
      change z = invertPoint p (radialPoint X X.radius) at hz
      subst z
      exact ⟨Or.inr ⟨radialPoint X X.radius, ⟨X.radius, le_rfl, rfl⟩, rfl⟩,
        ⟨radialPoint X X.radius, sqDist_radialPoint_self X X.radius, rfl⟩⟩
  have hwhole : range δ ∪ (range α ∪ range β) = compactifiedPointSet p (carrier X) := by
    rw [hδrange, hcircle]
    change insert 0 (invertPoint p '' stem X) ∪ (invertPoint p '' circle X) =
      insert 0 (invertPoint p '' (circle X ∪ stem X))
    rw [image_union]
    ext z
    simp only [mem_union, mem_insert_iff]
    tauto
  have h := lollipop_insertion_le_components K hK δ α β
    (invertedRayPath_injective X p hp)
    (invertedSemicirclePath_injective X p hp 1 (by norm_num))
    (invertedSemicirclePath_injective X p hp (-1) (by norm_num))
    hcycle htail hzero
  simpa only [hwhole] using h

end Lollipop.Geometry
