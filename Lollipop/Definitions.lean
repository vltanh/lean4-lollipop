module

public import Mathlib

@[expose] public section

/-!
# The two obstruction graphs

`pairWeight D E` is the exact extra pair allowance in the geometric reduction:
zero for a pair in neither graph, one in exactly one graph, and three in both.
No geometric assertions are included in the definitions below.
-/

namespace Lollipop

open Finset
open scoped Classical

variable {V : Type*}

noncomputable def pairWeight (D E : SimpleGraph V) (x y : V) : ℤ := by
  classical
  exact (if D.Adj x y then 1 else 0) + (if E.Adj x y then 1 else 0) +
    (if D.Adj x y ∧ E.Adj x y then 1 else 0)

theorem pairWeight_symm (D E : SimpleGraph V) (x y : V) :
    pairWeight D E x y = pairWeight D E y x := by
  classical
  simp only [pairWeight, D.adj_comm, E.adj_comm]

@[simp] theorem pairWeight_self (D E : SimpleGraph V) (x : V) :
    pairWeight D E x x = 0 := by
  classical
  simp [pairWeight]

theorem pairWeight_nonneg (D E : SimpleGraph V) (x y : V) :
    0 ≤ pairWeight D E x y := by
  classical
  unfold pairWeight
  split_ifs <;> norm_num

theorem pairWeight_le_three (D E : SimpleGraph V) (x y : V) :
    pairWeight D E x y ≤ 3 := by
  classical
  unfold pairWeight
  split_ifs <;> norm_num

theorem pairWeight_eq_zero (D E : SimpleGraph V) (x y : V)
    (hD : ¬ D.Adj x y) (hE : ¬ E.Adj x y) :
    pairWeight D E x y = 0 := by
  classical
  simp [pairWeight, hD, hE]

theorem pairWeight_eq_three (D E : SimpleGraph V) (x y : V)
    (hD : D.Adj x y) (hE : E.Adj x y) :
    pairWeight D E x y = 3 := by
  classical
  simp [pairWeight, hD, hE]

theorem pairWeight_eq_one (D E : SimpleGraph V) (x y : V)
    (hU : D.Adj x y ∨ E.Adj x y) (hI : ¬ (D ⊓ E).Adj x y) :
    pairWeight D E x y = 1 := by
  classical
  change ¬ (D.Adj x y ∧ E.Adj x y) at hI
  rcases hU with hD | hE
  · have hE : ¬ E.Adj x y := fun h => hI ⟨hD, h⟩
    simp [pairWeight, hD, hE]
  · have hD : ¬ D.Adj x y := fun h => hI ⟨h, hE⟩
    simp [pairWeight, hD, hE]

theorem pairWeight_complete_union (D E : SimpleGraph V) (x y : V)
    (hU : x ≠ y → D.Adj x y ∨ E.Adj x y) :
    pairWeight D E x y = (if x = y then 0 else 1) +
      2 * (if (D ⊓ E).Adj x y then 1 else 0) := by
  classical
  by_cases hxy : x = y
  · subst y
    simp
  · by_cases hI : (D ⊓ E).Adj x y
    · change D.Adj x y ∧ E.Adj x y at hI
      simp [pairWeight, hxy, hI.1, hI.2]
    · rw [pairWeight_eq_one D E x y (hU hxy) hI]
      simp [hxy, hI]

/-- The ordinary unweighted graph objective, with each undirected edge counted once. -/
noncomputable def sigma [Fintype V] (D E : SimpleGraph V) : ℕ := by
  classical
  exact D.edgeFinset.card + E.edgeFinset.card + (D ⊓ E).edgeFinset.card

end Lollipop
