module

public import Lollipop.Definitions
public import Lollipop.GraphStructure
public import Lollipop.IntegerFormula
public import Lollipop.Transfers

/-!
# The triangle-free weighted bound

For a complete bipartite intersection, label the two parts by signs `+1`
and `-1`. The doubled objective is

`2 * (sum m)^2 - (sum signed m)^2 - sum (m^2)`.

Positive integer weights give `sum (m^2) ≥ sum m`. The remaining square is
nonnegative, so the desired bound follows without estimating rounded part
sizes or introducing any real relaxation.
-/

@[expose] public section

namespace Lollipop

open Finset
open scoped BigOperators Classical

universe u

variable {V : Type u}

/-- The two color labels represented by the signs `+1` and `-1`. -/
def binarySign (c : Fin 2) : ℤ := if c = 0 then 1 else -1

theorem binarySign_mul_self (c : Fin 2) : binarySign c * binarySign c = 1 := by
  fin_cases c <;> norm_num [binarySign]

theorem binarySign_identity (a b : Fin 2) :
    (1 : ℤ) + 2 * (if a ≠ b then 1 else 0) =
      2 - binarySign a * binarySign b := by
  fin_cases a <;> fin_cases b <;> norm_num [binarySign]

/-- The `0,1,3` pair weight written using a two-part representation. -/
theorem pairWeight_eq_binarySign (D E : SimpleGraph V)
    (hcover : ∀ x y : V, x ≠ y → D.Adj x y ∨ E.Adj x y)
    (color : V → Fin 2)
    (hcolor : ∀ x y, (D ⊓ E).Adj x y ↔ color x ≠ color y)
    (x y : V) :
    pairWeight D E x y =
      2 - binarySign (color x) * binarySign (color y) -
        (if x = y then 1 else 0) := by
  classical
  rw [pairWeight_complete_union D E x y (hcover x y)]
  simp only [hcolor x y]
  by_cases hxy : x = y
  · subst y
    simp [binarySign_mul_self]
  · simpa [hxy] using binarySign_identity (color x) (color y)

section Finite

variable [Fintype V]

/-- Exact decomposition of the doubled objective into two squares and a
diagonal correction. -/
theorem energy_two_coloring_identity (D E : SimpleGraph V)
    (hcover : ∀ x y : V, x ≠ y → D.Adj x y ∨ E.Adj x y)
    (color : V → Fin 2)
    (hcolor : ∀ x y, (D ⊓ E).Adj x y ↔ color x ≠ color y)
    (m : V → ℤ) :
    energy (pairWeight D E) m =
      2 * (∑ x, m x) ^ 2 - (∑ x, binarySign (color x) * m x) ^ 2 -
        ∑ x, (m x) ^ 2 := by
  classical
  have hterm (x y : V) :
      pairWeight D E x y * m x * m y =
        2 * m x * m y -
          (binarySign (color x) * m x) * (binarySign (color y) * m y) -
          (if x = y then (m x) ^ 2 else 0) := by
    rw [pairWeight_eq_binarySign D E hcover color hcolor x y]
    by_cases hxy : x = y
    · subst y
      simp only [ite_true]
      ring
    · simp only [ite_eq_right hxy]
      ring
  have hproduct (f : V → ℤ) :
      (∑ x, ∑ y, f x * f y) = (∑ x, f x) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hdouble : (∑ x, ∑ y, (2 : ℤ) * m x * m y) =
      2 * (∑ x, m x) ^ 2 := by
    calc
      (∑ x, ∑ y, (2 : ℤ) * m x * m y) =
          ∑ x, (2 * m x) * (∑ y, m y) := by
            simp only [Finset.mul_sum]
      _ = (∑ x, 2 * m x) * (∑ y, m y) := by
        rw [Finset.sum_mul]
      _ = (2 * (∑ x, m x)) * (∑ y, m y) := by
        congr 1
        rw [Finset.mul_sum]
      _ = 2 * (∑ x, m x) ^ 2 := by ring
  unfold energy bilinear
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [hdouble, hproduct]
  simp

/-- Positive integral weights make the diagonal correction at least their
total mass. -/
theorem sum_weights_le_sum_squares (m : V → ℤ) (hm : ∀ x, 0 < m x) :
    (∑ x, m x) ≤ ∑ x, (m x) ^ 2 := by
  apply Finset.sum_le_sum
  intro x _
  have hx := hm x
  have hx0 : 0 ≤ m x := le_of_lt hx
  have hx1 : 0 ≤ m x - 1 := by omega
  nlinarith [mul_nonneg hx0 hx1]

/-- The doubled objective in the two-part case is at most `2 n² - n`. -/
theorem energy_le_two_sq_sub_mass_of_two_coloring (D E : SimpleGraph V)
    (hcover : ∀ x y : V, x ≠ y → D.Adj x y ∨ E.Adj x y)
    (color : V → Fin 2)
    (hcolor : ∀ x y, (D ⊓ E).Adj x y ↔ color x ≠ color y)
    (m : V → ℤ) (hm : ∀ x, 0 < m x) {n : ℕ}
    (hmass : (∑ x, m x) = (n : ℤ)) :
    energy (pairWeight D E) m ≤ 2 * (n : ℤ) ^ 2 - n := by
  rw [energy_two_coloring_identity D E hcover color hcolor m, hmass]
  have hs := sum_weights_le_sum_squares m hm
  rw [hmass] at hs
  nlinarith [sq_nonneg (∑ x, binarySign (color x) * m x)]

/-- The triangle-free branch of a complete multipartite intersection. -/
theorem energy_le_two_sq_sub_mass_of_triangleFree (D E : SimpleGraph V)
    (hcover : ∀ x y : V, x ≠ y → D.Adj x y ∨ E.Adj x y)
    (hpart : (D ⊓ E).IsCompleteMultipartite) (hfree : (D ⊓ E).CliqueFree 3)
    (m : V → ℤ) (hm : ∀ x, 0 < m x) {n : ℕ}
    (hmass : (∑ x, m x) = (n : ℤ)) :
    energy (pairWeight D E) m ≤ 2 * (n : ℤ) ^ 2 - n := by
  obtain ⟨color, hcolor⟩ := exists_exact_two_coloring (D ⊓ E) hpart hfree
  exact energy_le_two_sq_sub_mass_of_two_coloring D E hcover color hcolor m hm hmass

/-- For mass at least two, the triangle-free branch lies below the sharp
four-cluster bound. -/
theorem energy_le_graphBound_of_triangleFree (D E : SimpleGraph V)
    (hcover : ∀ x y : V, x ≠ y → D.Adj x y ∨ E.Adj x y)
    (hpart : (D ⊓ E).IsCompleteMultipartite) (hfree : (D ⊓ E).CliqueFree 3)
    (m : V → ℤ) (hm : ∀ x, 0 < m x) {n : ℕ} (hn : 2 ≤ n)
    (hmass : (∑ x, m x) = (n : ℤ)) :
    energy (pairWeight D E) m ≤ 2 * (graphBound n : ℤ) := by
  have hbound := energy_le_two_sq_sub_mass_of_triangleFree D E hcover hpart hfree m hm hmass
  have hclosed := int_sq_sub_one_le_graphBound n
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  nlinarith

end Finite

end Lollipop
