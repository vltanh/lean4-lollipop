module

public import Lollipop.Transfers

@[expose] public section

/-!
# Removing zero-weight vertices

Extension by zero preserves mass, energy and the number of positive
coordinates. Consequently a minimum-support optimum restricts to an optimum
on its positive support. This is an actual equivalence of finite sums; no
positivity or optimization assumption is smuggled into a graph definition.
-/

namespace Lollipop

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Active (m : V → ℤ) := {i : V // 0 < m i}

def extendWeight (m : V → ℤ) (w : Active m → ℤ) : V → ℤ :=
  fun i => if h : 0 < m i then w ⟨i, h⟩ else 0

@[simp] theorem extendWeight_active (m : V → ℤ) (w : Active m → ℤ)
    (i : Active m) : extendWeight m w i = w i := by
  simp [extendWeight, i.property]

theorem sum_extendWeight (m : V → ℤ) (w : Active m → ℤ) :
    (∑ i : V, extendWeight m w i) = ∑ i : Active m, w i := by
  apply Finset.sum_congr_set {i : V | 0 < m i}
  · intro i hi
    change 0 < m i at hi
    simp [extendWeight, hi]
  · intro i hi
    change ¬ 0 < m i at hi
    simp [extendWeight, hi]

theorem extendWeight_self (m : V → ℤ) (hm : ∀ i, 0 ≤ m i) :
    extendWeight m (fun i => m i) = m := by
  funext i
  by_cases hi : 0 < m i
  · simp [extendWeight, hi]
  · have hz : m i = 0 := le_antisymm (not_lt.mp hi) (hm i)
    simp [extendWeight, hi, hz]

theorem energy_extendWeight (W : V → V → ℤ) (m : V → ℤ)
    (w : Active m → ℤ) :
    energy W (extendWeight m w) =
      energy (fun i j : Active m => W i j) w := by
  unfold energy bilinear
  calc
    (∑ i : V, ∑ j : V, W i j * extendWeight m w i * extendWeight m w j) =
        ∑ i : Active m, ∑ j : V, W i j * w i * extendWeight m w j := by
      apply Finset.sum_congr_set {i : V | 0 < m i}
      · intro i hi
        change 0 < m i at hi
        simp [extendWeight, hi]
      · intro i hi
        change ¬ 0 < m i at hi
        simp [extendWeight, hi]
    _ = ∑ i : Active m, ∑ j : Active m, W i j * w i * w j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr_set {j : V | 0 < m j}
      · intro j hj
        change 0 < m j at hj
        simp [extendWeight, hj]
      · intro j hj
        change ¬ 0 < m j at hj
        simp [extendWeight, hj]

theorem support_extendWeight (m : V → ℤ) (w : Active m → ℤ) :
    weightSupport (extendWeight m w) =
      (weightSupport w).map (Function.Embedding.subtype (fun i => 0 < m i)) := by
  ext i
  simp only [mem_weightSupport, Finset.mem_map]
  constructor
  · intro hi
    have hp : 0 < m i := by
      by_contra hp
      simp [extendWeight, hp] at hi
    refine ⟨⟨i, hp⟩, ?_, rfl⟩
    simpa [extendWeight, hp] using hi
  · rintro ⟨j, hj, rfl⟩
    simpa using hj

theorem card_support_extendWeight (m : V → ℤ) (w : Active m → ℤ) :
    (weightSupport (extendWeight m w)).card = (weightSupport w).card := by
  rw [support_extendWeight, Finset.card_map]

theorem admissible_extendWeight {n : ℕ} (m : V → ℤ) (w : Active m → ℤ)
    (hw : admissible n w) : admissible n (extendWeight m w) := by
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hi : 0 < m i
    · simpa [extendWeight, hi] using hw.1 ⟨i, hi⟩
    · simp [extendWeight, hi]
  · rw [sum_extendWeight]
    exact hw.2

theorem admissible_active {n : ℕ} {m : V → ℤ} (hm : admissible n m) :
    admissible n (fun i : Active m => m i) := by
  refine ⟨fun i => (i.property).le, ?_⟩
  rw [← sum_extendWeight, extendWeight_self m hm.1]
  exact hm.2

theorem energy_active (W : V → V → ℤ) (m : V → ℤ) (hm : ∀ i, 0 ≤ m i) :
    energy (fun i j : Active m => W i j) (fun i : Active m => m i) =
      energy W m := by
  rw [← energy_extendWeight, extendWeight_self m hm]

theorem optimal_active {n : ℕ} {W : V → V → ℤ} {m : V → ℤ}
    (hopt : IsOptimal n W m) :
    IsOptimal n (fun i j : Active m => W i j) (fun i : Active m => m i) := by
  refine ⟨admissible_active hopt.admissible, ?_, ?_⟩
  · intro w hw
    have h := hopt.maximal (extendWeight m w) (admissible_extendWeight m w hw)
    rw [energy_extendWeight] at h
    rw [energy_active W m hopt.admissible.1]
    exact h
  · intro w hw heq
    have he : energy W (extendWeight m w) = energy W m := by
      rw [energy_extendWeight, heq, energy_active W m hopt.admissible.1]
    have h := hopt.minimal (extendWeight m w) (admissible_extendWeight m w hw) he
    rw [card_support_extendWeight] at h
    have hself : (weightSupport m).card =
        (weightSupport (fun i : Active m => m i)).card := by
      rw [← card_support_extendWeight m (fun i : Active m => m i),
        extendWeight_self m hopt.admissible.1]
    rwa [hself] at h

end Lollipop
