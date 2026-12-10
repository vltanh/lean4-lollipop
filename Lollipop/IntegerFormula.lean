module

public import Mathlib

@[expose] public section

/-!
# The exact four-cluster maximum

The objective is `a*b + 3*(a*c + a*d + b*c + b*d + c*d)`.  It is the
four-type extremal graph objective, with the exceptional pair given weight
one and the other five pairs given weight three.

The proof has two parts.  A sum-of-squares identity gives the upper bound.
For the five exceptional residue classes, equality in the continuous
integer bound would force `a = b`, `c = d`, and `|16*a - 3*n| ≤ 2`, which
is impossible modulo sixteen.  Sixteen small explicit quartets, translated
by `(3*k, 3*k, 5*k, 5*k)`, attain the upper bound for every `n`.

All finite arithmetic here is performed by proof-producing Lean tactics.
There is no externally generated certificate or native computation oracle.
-/

namespace Lollipop

/-- The one-unit correction in the exact four-cluster maximum. -/
def correction (n : ℕ) : ℕ :=
  if n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 8 ∨
      n % 16 = 14 ∨ n % 16 = 15 then 1 else 0

/-- The exact maximum of the two-graph objective. -/
def graphBound (n : ℕ) : ℕ := 33 * n ^ 2 / 32 - correction n

theorem correction_le_one (n : ℕ) : correction n ≤ 1 := by
  unfold correction
  split_ifs <;> omega

/-- A convenient comparison with the balanced three-type construction. -/
theorem sq_sub_one_le_graphBound (n : ℕ) : n ^ 2 - 1 ≤ graphBound n := by
  have hc := correction_le_one n
  have hd : n ^ 2 ≤ 33 * n ^ 2 / 32 := by omega
  unfold graphBound
  omega

theorem int_sq_sub_one_le_graphBound (n : ℕ) :
    (n : ℤ) ^ 2 - 1 ≤ (graphBound n : ℤ) := by
  have hc := correction_le_one n
  have hd : n ^ 2 ≤ 33 * n ^ 2 / 32 := by omega
  have h : n ^ 2 ≤ graphBound n + 1 := by
    unfold graphBound
    omega
  have hcast : (n : ℤ) ^ 2 ≤ (graphBound n : ℤ) + 1 := by
    exact_mod_cast h
  omega

/-- The exceptional pair has weight one; all other distinct pairs have
weight three.  This form avoids truncated natural-number subtraction. -/
def clusterScore (a b c d : ℕ) : ℕ :=
  a * b + 3 * (a * c + a * d + b * c + b * d + c * d)

/-- The exact defect from the continuous optimum is a sum of squares. -/
theorem clusterScore_sos (a b c d : ℕ) :
    33 * ((a : ℤ) + b + c + d) ^ 2 =
      32 * (clusterScore a b c d : ℤ) +
        (5 * ((a : ℤ) + b) - 3 * ((c : ℤ) + d)) ^ 2 +
        8 * ((a : ℤ) - b) ^ 2 + 24 * ((c : ℤ) - d) ^ 2 := by
  simp only [clusterScore, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem clusterScore_continuous_bound (a b c d : ℕ) :
    32 * clusterScore a b c d ≤ 33 * (a + b + c + d) ^ 2 := by
  have hs := clusterScore_sos a b c d
  have h : (32 : ℤ) * (clusterScore a b c d : ℤ) ≤
      33 * ((a : ℤ) + b + c + d) ^ 2 := by
    nlinarith only [hs, sq_nonneg (5 * ((a : ℤ) + b) - 3 * ((c : ℤ) + d)),
      sq_nonneg ((a : ℤ) - b), sq_nonneg ((c : ℤ) - d)]
  exact_mod_cast h

private theorem int_square_ge_one {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  by_cases hneg : x ≤ -1
  · nlinarith only [hneg, sq_nonneg (x + 1)]
  · have hpos : 1 ≤ x := by omega
    nlinarith only [hpos, sq_nonneg (x - 1)]

private theorem int_between_two_of_square_le_four {x : ℤ} (hx : x ^ 2 ≤ 4) :
    -2 ≤ x ∧ x ≤ 2 := by
  constructor
  · by_contra h
    have hneg : x ≤ -3 := by omega
    nlinarith only [hx, hneg, sq_nonneg (x + 3)]
  · by_contra h
    have hpos : 3 ≤ x := by omega
    nlinarith only [hx, hpos, sq_nonneg (x - 3)]

/-- Squaring modulo thirty-two only requires the residue modulo sixteen. -/
private theorem square_remainder (n : ℕ) :
    (33 * n ^ 2) % 32 = (n % 16) ^ 2 % 32 := by
  have hpoly : 33 * n ^ 2 =
      32 * (264 * (n / 16) ^ 2 + 33 * (n / 16) * (n % 16)) +
        33 * (n % 16) ^ 2 := by
    calc
      33 * n ^ 2 = 33 * (n % 16 + 16 * (n / 16)) ^ 2 := by
        rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [hpoly]
  norm_num [Nat.add_mod, Nat.mul_mod]

/-- The unrestricted upper bound, including all small and exceptional cases. -/
theorem clusterScore_le_graphBound (a b c d : ℕ) :
    clusterScore a b c d ≤ graphBound (a + b + c + d) := by
  let n := a + b + c + d
  let q := clusterScore a b c d
  have hmul : 32 * q ≤ 33 * n ^ 2 := by
    simpa only [n, q] using clusterScore_continuous_bound a b c d
  have hfloor : q ≤ 33 * n ^ 2 / 32 := by omega
  change q ≤ 33 * n ^ 2 / 32 - correction n
  by_cases hbad : n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 8 ∨
      n % 16 = 14 ∨ n % 16 = 15
  · rw [correction, ite_eq_left hbad]
    have hne : q ≠ 33 * n ^ 2 / 32 := by
      intro heq
      have hrem : (33 * n ^ 2) % 32 ≤ 4 := by
        rw [square_remainder]
        rcases hbad with h | h | h | h | h <;> norm_num [h]
      have hgapNat : 33 * n ^ 2 ≤ 32 * q + 4 := by
        have hdivision := Nat.mod_add_div (33 * n ^ 2) 32
        omega
      have hgapNat' : 33 * (a + b + c + d) ^ 2 ≤
          32 * clusterScore a b c d + 4 := by
        simpa only [n, q] using hgapNat
      have hgap : (33 : ℤ) * ((a : ℤ) + b + c + d) ^ 2 ≤
          32 * (clusterScore a b c d : ℤ) + 4 := by
        exact_mod_cast hgapNat'
      let t : ℤ := 5 * ((a : ℤ) + b) - 3 * ((c : ℤ) + d)
      have hsos : (33 : ℤ) * ((a : ℤ) + b + c + d) ^ 2 =
          32 * (clusterScore a b c d : ℤ) + t ^ 2 +
            8 * ((a : ℤ) - b) ^ 2 + 24 * ((c : ℤ) - d) ^ 2 := by
        simpa only [t] using clusterScore_sos a b c d
      have hab : a = b := by
        by_contra h
        have hneInt : (a : ℤ) - b ≠ 0 := by
          intro hz
          have habInt : (a : ℤ) = b := sub_eq_zero.mp hz
          exact h (by exact_mod_cast habInt)
        have hsq := int_square_ge_one hneInt
        nlinarith only [hsos, hgap, hsq, sq_nonneg t, sq_nonneg ((c : ℤ) - d)]
      have hcd : c = d := by
        by_contra h
        have hneInt : (c : ℤ) - d ≠ 0 := by
          intro hz
          have hcdInt : (c : ℤ) = d := sub_eq_zero.mp hz
          exact h (by exact_mod_cast hcdInt)
        have hsq := int_square_ge_one hneInt
        nlinarith only [hsos, hgap, hsq, sq_nonneg t, sq_nonneg ((a : ℤ) - b)]
      have ht : t ^ 2 ≤ 4 := by
        nlinarith only [hsos, hgap, sq_nonneg ((a : ℤ) - b),
          sq_nonneg ((c : ℤ) - d)]
      obtain ⟨htlo, hthi⟩ := int_between_two_of_square_le_four ht
      have htform : t = 16 * (a : ℤ) - 3 * (n : ℤ) := by
        simp only [t, n, Nat.cast_add, ← hab, ← hcd]
        ring
      have hlo : 3 * n ≤ 16 * a + 2 := by
        have h : (3 : ℤ) * (n : ℤ) ≤ 16 * (a : ℤ) + 2 := by
          linarith only [htlo, htform]
        exact_mod_cast h
      have hhi : 16 * a ≤ 3 * n + 2 := by
        have h : (16 : ℤ) * (a : ℤ) ≤ 3 * (n : ℤ) + 2 := by
          linarith only [hthi, htform]
        exact_mod_cast h
      rcases hbad with h | h | h | h | h <;> omega
    omega
  · simpa only [correction, ite_eq_right hbad, Nat.sub_zero] using hfloor

theorem clusterScore_le_graphBound_of_sum {n a b c d : ℕ}
    (hsum : a + b + c + d = n) : clusterScore a b c d ≤ graphBound n := by
  simpa only [hsum] using clusterScore_le_graphBound a b c d

/-- Translating a quartet along the continuous optimizer has a universal
increment depending only on its total weight. -/
theorem clusterScore_shift (a b c d k : ℕ) :
    clusterScore (3 * k + a) (3 * k + b) (5 * k + c) (5 * k + d) =
      264 * k ^ 2 + 33 * k * (a + b + c + d) + clusterScore a b c d := by
  unfold clusterScore
  ring

/-- Optimal quartets for the sixteen possible remainders.  The default
branch is used only at remainder fifteen in the theorems below. -/
def residueWeights (r : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match r with
  | 0 => (0, 0, 0, 0)
  | 1 => (1, 0, 0, 0)
  | 2 => (1, 0, 1, 0)
  | 3 => (1, 0, 1, 1)
  | 4 => (1, 1, 1, 1)
  | 5 => (1, 1, 2, 1)
  | 6 => (1, 1, 2, 2)
  | 7 => (2, 1, 2, 2)
  | 8 => (2, 1, 3, 2)
  | 9 => (2, 1, 3, 3)
  | 10 => (2, 2, 3, 3)
  | 11 => (2, 2, 4, 3)
  | 12 => (2, 2, 4, 4)
  | 13 => (3, 2, 4, 4)
  | 14 => (3, 3, 4, 4)
  | _ => (3, 3, 5, 4)

private theorem residueWeights_sum (r : ℕ) (hr : r < 16) :
    let p := residueWeights r
    p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = r := by
  interval_cases r <;> norm_num [residueWeights]

private theorem residueWeights_score (r : ℕ) (hr : r < 16) :
    let p := residueWeights r
    clusterScore p.1 p.2.1 p.2.2.1 p.2.2.2 = graphBound r := by
  interval_cases r <;>
    norm_num [residueWeights, clusterScore, graphBound, correction]

/-- The exact quasipolynomial translation law, with no restriction on `k`. -/
theorem graphBound_residue (k r : ℕ) (hr : r < 16) :
    graphBound (16 * k + r) =
      264 * k ^ 2 + 33 * k * r + graphBound r := by
  have hmod : (16 * k + r) % 16 = r := by omega
  have hpoly : 33 * (16 * k + r) ^ 2 =
      32 * (264 * k ^ 2 + 33 * k * r) + 33 * r ^ 2 := by ring
  have hdiv : 33 * (16 * k + r) ^ 2 / 32 =
      264 * k ^ 2 + 33 * k * r + 33 * r ^ 2 / 32 := by
    rw [hpoly]
    omega
  unfold graphBound correction
  rw [hmod, hdiv]
  interval_cases r <;> norm_num

/-- An explicit optimal quartet for every input size. -/
def optimalWeights (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let p := residueWeights (n % 16)
  (3 * (n / 16) + p.1,
   3 * (n / 16) + p.2.1,
   5 * (n / 16) + p.2.2.1,
   5 * (n / 16) + p.2.2.2)

theorem optimalWeights_sum (n : ℕ) :
    let p := optimalWeights n
    p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = n := by
  have hr : n % 16 < 16 := Nat.mod_lt n (by decide)
  have hs := residueWeights_sum (n % 16) hr
  have hd := Nat.mod_add_div n 16
  dsimp only at hs
  dsimp only [optimalWeights]
  omega

theorem optimalWeights_score (n : ℕ) :
    let p := optimalWeights n
    clusterScore p.1 p.2.1 p.2.2.1 p.2.2.2 = graphBound n := by
  have hr : n % 16 < 16 := Nat.mod_lt n (by decide)
  have hs := residueWeights_sum (n % 16) hr
  have hq := residueWeights_score (n % 16) hr
  dsimp only at hs hq
  dsimp only [optimalWeights]
  rw [clusterScore_shift, hs, hq]
  have hn : 16 * (n / 16) + n % 16 = n := by omega
  simpa only [hn] using (graphBound_residue (n / 16) (n % 16) hr).symm

/-- Attainment is explicit and holds for all sizes, including zero. -/
theorem exists_clusterScore_eq_graphBound (n : ℕ) :
    ∃ a b c d : ℕ, a + b + c + d = n ∧
      clusterScore a b c d = graphBound n := by
  refine ⟨(optimalWeights n).1, (optimalWeights n).2.1,
    (optimalWeights n).2.2.1, (optimalWeights n).2.2.2, ?_, ?_⟩
  · exact optimalWeights_sum n
  · exact optimalWeights_score n

/-- A formulation of the exact maximum independent of the chosen optimizer. -/
theorem graphBound_isGreatest (n : ℕ) :
    IsGreatest
      {q : ℕ | ∃ a b c d : ℕ,
        a + b + c + d = n ∧ q = clusterScore a b c d}
      (graphBound n) := by
  constructor
  · obtain ⟨a, b, c, d, hsum, hscore⟩ := exists_clusterScore_eq_graphBound n
    exact ⟨a, b, c, d, hsum, hscore.symm⟩
  · rintro q ⟨a, b, c, d, hsum, rfl⟩
    exact clusterScore_le_graphBound_of_sum hsum

end Lollipop
