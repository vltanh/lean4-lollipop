module

public import Lollipop.GeometryFiniteness

@[expose] public section

/-!
# An ordinary point outside every finite arrangement

Choose a horizontal line above all circles and then a point to the right
of every nonhorizontal supporting line. This includes degenerate families
and the empty arrangement.
-/

namespace Lollipop.Geometry

open Set
open scoped BigOperators

theorem exists_point_notMem_arrangement {n : ℕ} (A : Fin n → Lollipop) :
    ∃ p : Point, p ∉ arrangement A := by
  classical
  let y : ℝ := 1 + ∑ i, (|((A i).center.2)| + (A i).radius)
  have hy (i : Fin n) : (A i).center.2 + (A i).radius < y := by
    have hs : |((A i).center.2)| + (A i).radius ≤
        ∑ j : Fin n, (|((A j).center.2)| + (A j).radius) :=
      Finset.single_le_sum (f := fun j : Fin n => |((A j).center.2)| + (A j).radius)
        (fun j _ => add_nonneg (abs_nonneg _) (le_of_lt (A j).radius_pos))
        (Finset.mem_univ i)
    dsimp [y]
    linarith [le_abs_self ((A i).center.2)]
  let lineX (i : Fin n) : ℝ := (A i).center.1 +
    (y - (A i).center.2) / (A i).direction.2 * (A i).direction.1
  let x : ℝ := 1 + ∑ i, |lineX i|
  have hx (i : Fin n) : lineX i < x := by
    have hs : |lineX i| ≤ ∑ j : Fin n, |lineX j| :=
      Finset.single_le_sum (f := fun j : Fin n => |lineX j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [x]
    linarith [le_abs_self (lineX i)]
  refine ⟨(x, y), ?_⟩
  intro hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  rcases hi with hc | ⟨t, ht, he⟩
  · change (x - (A i).center.1) ^ 2 + (y - (A i).center.2) ^ 2 =
      (A i).radius ^ 2 at hc
    have hr := (A i).radius_pos
    have hyi := hy i
    nlinarith [sq_nonneg (x - (A i).center.1)]
  · have he1 : x = (A i).center.1 + t * (A i).direction.1 := congrArg Prod.fst he
    have he2 : y = (A i).center.2 + t * (A i).direction.2 := congrArg Prod.snd he
    have hd : (A i).direction.2 ≠ 0 := by
      intro h
      rw [h, mul_zero, add_zero] at he2
      have hyi := hy i
      have hr := (A i).radius_pos
      linarith
    have ht' : t = (y - (A i).center.2) / (A i).direction.2 := by
      apply (eq_div_iff hd).mpr
      linarith
    have hxe : x = lineX i := by simpa only [lineX, ht'] using he1
    exact (ne_of_gt (hx i)) hxe

end Lollipop.Geometry
