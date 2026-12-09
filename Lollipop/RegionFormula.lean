module

public import Lollipop.IntegerFormula

@[expose] public section

/-!
# Arithmetic form of the region-count formula

This module proves the arithmetic substitution in the lollipop argument.
It does not identify a combinatorial allowance with the number of connected
components of a planar complement. That identification requires the geometric
reduction and attainability arguments discussed separately in the paper.
-/

namespace Lollipop

/-- The proposed geometric maximum, expressed as a natural-number formula.
This definition makes no geometric assertion. -/
def regionFormula (n : ℕ) : ℕ :=
  97 * n ^ 2 / 32 - n + 1 - correction n

/-- An exact identity avoiding any truncated-subtraction ambiguity at zero. -/
theorem twice_choose_two_add (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  cases n with
  | zero => norm_num
  | succ k =>
    change 2 * (k + 1).choose 2 + (k + 1) = (k + 1) ^ 2
    have h : 2 * (k + 1).choose 2 = (k + 1) * k := by
      simpa [Nat.mul_comm] using
        (Nat.descFactorial_eq_factorial_mul_choose (k + 1) 2).symm
    nlinarith only [h]

/-- The correction never exceeds the uncorrected integer bound. -/
theorem correction_le_uncorrected (n : ℕ) : correction n ≤ 33 * n ^ 2 / 32 := by
  by_cases hn : n = 0
  · subst n
    norm_num [correction]
  · have hc := correction_le_one n
    have hnpos : 1 ≤ n := by omega
    have hsq : 1 ≤ n ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul hnpos hnpos
    have hfloor : n ^ 2 ≤ 33 * n ^ 2 / 32 := by omega
    omega

theorem graphBound_add_correction (n : ℕ) :
    graphBound n + correction n = 33 * n ^ 2 / 32 := by
  exact Nat.sub_add_cancel (correction_le_uncorrected n)

theorem ninetyseven_division (n : ℕ) :
    97 * n ^ 2 / 32 = 2 * n ^ 2 + 33 * n ^ 2 / 32 := by
  have hpoly : 97 * n ^ 2 = 32 * (2 * n ^ 2) + 33 * n ^ 2 := by ring
  rw [hpoly]
  omega

/-- The crossing allowance plus Euler's `n+1` term is exactly the stated
quasipolynomial, for every natural input including zero. -/
theorem region_allowance_eq_formula (n : ℕ) :
    n + 4 * n.choose 2 + graphBound n + 1 = regionFormula n := by
  have hchoose := twice_choose_two_add n
  have hgraph := graphBound_add_correction n
  have hdivision := ninetyseven_division n
  unfold regionFormula
  omega

/-- The arithmetic consequence of a crossing bound and a region-count identity.
The hypotheses are explicit; no geometric bridge is assumed by a definition. -/
theorem region_bound_of_crossing_bound {n C R : ℕ}
    (hcross : C ≤ 4 * n.choose 2 + graphBound n)
    (hregions : R = C + n + 1) : R ≤ regionFormula n := by
  rw [← region_allowance_eq_formula]
  omega

@[simp] theorem regionFormula_zero : regionFormula 0 = 1 := by
  norm_num [regionFormula, correction]

@[simp] theorem regionFormula_one : regionFormula 1 = 2 := by
  norm_num [regionFormula, correction]

theorem regionFormula_eighteen : regionFormula 18 = 964 := by
  norm_num [regionFormula, correction]

theorem regionFormula_twenty : regionFormula 20 = 1193 := by
  norm_num [regionFormula, correction]

end Lollipop
