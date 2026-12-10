module

public import Lollipop.GeometryPairCrossings

@[expose] public section

noncomputable section

namespace Lollipop.Geometry

theorem sqDist_radialPoint_self (A : Lollipop) (t : ℝ) :
    sqDist (radialPoint A t) A.center = t ^ 2 := by
  dsimp [sqDist, radialPoint]
  linear_combination t ^ 2 * A.direction_unit

theorem circle_stem_point_eq_anchor (A : Lollipop) (p : Point)
    (hc : p ∈ circle A) (hs : p ∈ stem A) :
    p = radialPoint A A.radius := by
  obtain ⟨t, ht, hp⟩ := hs
  have heq : t ^ 2 = A.radius ^ 2 := by
    change sqDist p A.center = A.radius ^ 2 at hc
    rw [hp, sqDist_radialPoint_self] at hc
    exact hc
  have htr : t = A.radius := by
    nlinarith only [heq, ht, A.radius_pos]
  simpa only [htr] using hp

/-- Four primitive intersection sets are disjoint when neither anchor is
on the other lollipop. This includes the exclusion of anchor--stem hits. -/
theorem carrier_intersection_encard_eq_sum (A B : Lollipop)
    (hA : radialPoint A A.radius ∉ carrier B)
    (hB : radialPoint B B.radius ∉ carrier A) :
    (carrier A ∩ carrier B).encard =
      (circle A ∩ circle B).encard + (circle A ∩ stem B).encard +
        (stem A ∩ circle B).encard + (stem A ∩ stem B).encard := by
  let cc := circle A ∩ circle B
  let cs := circle A ∩ stem B
  let sc := stem A ∩ circle B
  let ss := stem A ∩ stem B
  have hA' (p : Point) (hc : p ∈ circle A) (hs : p ∈ stem A)
      (hb : p ∈ carrier B) : False := by
    have hp := circle_stem_point_eq_anchor A p hc hs
    rw [hp] at hb
    exact hA hb
  have hB' (p : Point) (hc : p ∈ circle B) (hs : p ∈ stem B)
      (ha : p ∈ carrier A) : False := by
    have hp := circle_stem_point_eq_anchor B p hc hs
    rw [hp] at ha
    exact hB ha
  have h12 : Disjoint cc cs := by
    apply Set.disjoint_left.2
    intro p hp hq
    exact hB' p hp.2 hq.2 (Or.inl hp.1)
  have h123 : Disjoint (cc ∪ cs) sc := by
    apply Set.disjoint_left.2
    intro p hp hq
    rcases hp with hp | hp
    · exact hA' p hp.1 hq.1 (Or.inl hp.2)
    · exact hA' p hp.1 hq.1 (Or.inr hp.2)
  have h1234 : Disjoint ((cc ∪ cs) ∪ sc) ss := by
    apply Set.disjoint_left.2
    intro p hp hq
    rcases hp with (hp | hp) | hp
    · exact hA' p hp.1 hq.1 (Or.inl hp.2)
    · exact hA' p hp.1 hq.1 (Or.inr hp.2)
    · exact hB' p hp.2 hq.2 (Or.inr hp.1)
  have hdecomp : carrier A ∩ carrier B = ((cc ∪ cs) ∪ sc) ∪ ss := by
    ext p
    change (p ∈ circle A ∨ p ∈ stem A) ∧ (p ∈ circle B ∨ p ∈ stem B) ↔
      (((p ∈ circle A ∧ p ∈ circle B) ∨ (p ∈ circle A ∧ p ∈ stem B)) ∨
        (p ∈ stem A ∧ p ∈ circle B)) ∨ (p ∈ stem A ∧ p ∈ stem B)
    tauto
  rw [hdecomp, Set.encard_union_eq h1234,
    Set.encard_union_eq h123, Set.encard_union_eq h12]

end Lollipop.Geometry
