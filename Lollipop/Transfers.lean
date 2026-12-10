module

public import Mathlib

@[expose] public section

/-!
# Integral weight transfers

The quadratic form is doubled, so every calculation takes place in `ℤ`.
Weights are optimized on a fixed finite vertex set; the graphs and the matrix
are never changed. All statements below have proof terms and use no external
computation. Observed compiler and checker results are recorded in docs/VERIFICATION.md.
-/

namespace Lollipop

open Finset

variable {V : Type*} [Fintype V]

/-- The bilinear form associated with an integer matrix. -/
def bilinear (W : V → V → ℤ) (a b : V → ℤ) : ℤ :=
  ∑ i, ∑ j, W i j * a i * b j

/-- Twice the unordered weighted edge objective for a symmetric zero-diagonal matrix. -/
def energy (W : V → V → ℤ) (m : V → ℤ) : ℤ := bilinear W m m

/-- A matrix row evaluated against the weights. -/
def rowWeight (W : V → V → ℤ) (m : V → ℤ) (i : V) : ℤ :=
  ∑ j, W i j * m j

/-- Vertices carrying strictly positive mass. -/
def weightSupport (m : V → ℤ) : Finset V := univ.filter (fun i => 0 < m i)

/-- Nonnegative integral weights with the prescribed total mass. -/
def admissible (n : ℕ) (m : V → ℤ) : Prop :=
  (∀ i, 0 ≤ m i) ∧ ∑ i, m i = (n : ℤ)

/-- A maximum with the fewest positive-weight vertices among all maxima. -/
structure IsOptimal (n : ℕ) (W : V → V → ℤ) (m : V → ℤ) : Prop where
  admissible : Lollipop.admissible n m
  maximal : ∀ w, Lollipop.admissible n w → energy W w ≤ energy W m
  minimal : ∀ w, Lollipop.admissible n w → energy W w = energy W m →
    (weightSupport m).card ≤ (weightSupport w).card

@[simp] theorem mem_weightSupport {m : V → ℤ} {i : V} :
    i ∈ weightSupport m ↔ 0 < m i := by
  simp [weightSupport]

theorem admissible_coordinate_le {n : ℕ} {m : V → ℤ}
    (hm : admissible n m) (i : V) : m i ≤ (n : ℤ) := by
  calc
    m i ≤ ∑ j, m j :=
      Finset.single_le_sum (fun j _ => hm.1 j) (Finset.mem_univ i)
    _ = (n : ℤ) := hm.2

/-- Encode an admissible integral vector in a finite product. -/
private def boundedLift (n : ℕ) (m : V → ℤ) (hm : admissible n m) :
    V → Fin (n + 1) := fun i =>
  ⟨(m i).toNat, by
    have hlo := hm.1 i
    have hhi := admissible_coordinate_le hm i
    omega⟩

private theorem boundedLift_coe (n : ℕ) (m : V → ℤ)
    (hm : admissible n m) :
    (fun i => ((boundedLift n m hm i).val : ℤ)) = m := by
  funext i
  change ((m i).toNat : ℤ) = m i
  have hmi := hm.1 i
  omega

/-- Finite maximization, followed by finite minimization of the support size. -/
theorem exists_optimal_weight (W : V → V → ℤ) (n : ℕ) (m₀ : V → ℤ)
    (hm₀ : admissible n m₀) : ∃ m, IsOptimal n W m := by
  classical
  let decode : (V → Fin (n + 1)) → (V → ℤ) := fun a i => (a i).val
  let F : Finset (V → Fin (n + 1)) :=
    univ.filter (fun a => ∑ i, decode a i = (n : ℤ))
  have hmem (a : V → Fin (n + 1)) :
      a ∈ F ↔ admissible n (decode a) := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ha
      refine ⟨?_, ha⟩
      intro i
      dsimp [decode]
      positivity
    · exact fun ha => ha.2
  have hdecode (m : V → ℤ) (hm : admissible n m) :
      decode (boundedLift n m hm) = m := by
    exact boundedLift_coe n m hm
  have hlift (m : V → ℤ) (hm : admissible n m) :
      boundedLift n m hm ∈ F := by
    apply (hmem _).2
    rw [hdecode]
    exact hm
  have hF : F.Nonempty := ⟨boundedLift n m₀ hm₀, hlift m₀ hm₀⟩
  obtain ⟨a, ha, hmax⟩ :=
    F.exists_max_image (fun a => energy W (decode a)) hF
  let G := F.filter (fun b => energy W (decode b) = energy W (decode a))
  have hG : G.Nonempty := by
    refine ⟨a, ?_⟩
    simp [G, ha]
  obtain ⟨b, hb, hmin⟩ :=
    G.exists_min_image (fun b => (weightSupport (decode b)).card) hG
  have hbF : b ∈ F := (Finset.mem_filter.mp hb).1
  have hbE : energy W (decode b) = energy W (decode a) :=
    (Finset.mem_filter.mp hb).2
  refine ⟨decode b, ?_⟩
  refine { admissible := (hmem b).1 hbF, maximal := ?_, minimal := ?_ }
  · intro m hm
    have h := hmax (boundedLift n m hm) (hlift m hm)
    rw [hdecode] at h
    calc
      energy W m ≤ energy W (decode a) := h
      _ = energy W (decode b) := hbE.symm
  · intro m hm heq
    have hmG : boundedLift n m hm ∈ G := by
      apply Finset.mem_filter.mpr
      refine ⟨hlift m hm, ?_⟩
      rw [hdecode, heq, hbE]
    have h := hmin (boundedLift n m hm) hmG
    rw [hdecode] at h
    exact h

/-- Change weights along an integral direction. -/
def shift (m z : V → ℤ) (t : ℤ) : V → ℤ := fun i => m i + t * z i

theorem sum_shift (m z : V → ℤ) (t : ℤ) :
    ∑ i, shift m z t i = (∑ i, m i) + t * ∑ i, z i := by
  simp [shift, Finset.sum_add_distrib, Finset.mul_sum]

theorem bilinear_add_left (W : V → V → ℤ) (a b c : V → ℤ) :
    bilinear W (a + b) c = bilinear W a c + bilinear W b c := by
  simp only [bilinear, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem bilinear_add_right (W : V → V → ℤ) (a b c : V → ℤ) :
    bilinear W a (b + c) = bilinear W a b + bilinear W a c := by
  simp only [bilinear, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem bilinear_sub_left (W : V → V → ℤ) (a b c : V → ℤ) :
    bilinear W (a - b) c = bilinear W a c - bilinear W b c := by
  simp only [bilinear, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem bilinear_sub_right (W : V → V → ℤ) (a b c : V → ℤ) :
    bilinear W a (b - c) = bilinear W a b - bilinear W a c := by
  simp only [bilinear, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem bilinear_symm {W : V → V → ℤ}
    (hW : ∀ i j, W i j = W j i) (a b : V → ℤ) :
    bilinear W a b = bilinear W b a := by
  unfold bilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hW j i]
  ring

/-- Exact expansion; symmetry is not needed for the endpoint argument. -/
theorem energy_shift (W : V → V → ℤ) (m z : V → ℤ) (t : ℤ) :
    energy W (shift m z t) = energy W m +
      t * (bilinear W m z + bilinear W z m) + t ^ 2 * energy W z := by
  calc
    energy W (shift m z t) =
        ∑ i, ∑ j, (W i j * m i * m j +
          t * (W i j * m i * z j) +
          t * (W i j * z i * m j) +
          t ^ 2 * (W i j * z i * z j)) := by
      unfold energy bilinear shift
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = energy W m + t * bilinear W m z + t * bilinear W z m +
        t ^ 2 * energy W z := by
      simp only [energy, bilinear, Finset.sum_add_distrib, Finset.mul_sum]
    _ = energy W m + t * (bilinear W m z + bilinear W z m) +
        t ^ 2 * energy W z := by ring

/-- A shift supported on the original support cannot introduce a new active vertex. -/
theorem support_shift_subset {m z : V → ℤ} (t : ℤ)
    (hm : ∀ i, 0 ≤ m i) (hz : ∀ i, m i = 0 → z i = 0) :
    weightSupport (shift m z t) ⊆ weightSupport m := by
  intro i hi
  apply mem_weightSupport.mpr
  have hi' := mem_weightSupport.mp hi
  by_contra h
  have hmi : m i = 0 := by have := hm i; omega
  have hzi := hz i hmi
  simp [shift, hmi, hzi] at hi'

/-- Removing one positive coordinate strictly decreases the support size. -/
theorem support_lt_of_shift {m z : V → ℤ} {t : ℤ} {a : V}
    (hm : ∀ i, 0 ≤ m i) (hz : ∀ i, m i = 0 → z i = 0)
    (ha : 0 < m a) (hdrop : shift m z t a = 0) :
    (weightSupport (shift m z t)).card < (weightSupport m).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨support_shift_subset t hm hz, ?_⟩
  intro heq
  have hamem : a ∈ weightSupport m := mem_weightSupport.mpr ha
  rw [← heq] at hamem
  have hapos := mem_weightSupport.mp hamem
  rw [hdrop] at hapos
  omega

/--
A ternary, mass-preserving direction of nonnegative curvature reaches an integral
endpoint of its feasible interval without lowering the objective. At least one
support vertex disappears. The endpoint is selected by the sign of the linear
coefficient, so no real-variable convexity or rounding is needed.
-/
theorem exists_support_reducing_shift {n : ℕ} {W : V → V → ℤ}
    {m z : V → ℤ} (hm : admissible n m)
    (hternary : ∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1)
    (hsum : ∑ i, z i = 0)
    (hzero : ∀ i, m i = 0 → z i = 0)
    (hpos : ∃ i, z i = 1) (hneg : ∃ i, z i = -1)
    (hcurvature : 0 ≤ energy W z) :
    ∃ t : ℤ, admissible n (shift m z t) ∧
      energy W m ≤ energy W (shift m z t) ∧
      (weightSupport (shift m z t)).card < (weightSupport m).card := by
  classical
  let P : Finset V := univ.filter (fun i => z i = 1)
  let N : Finset V := univ.filter (fun i => z i = -1)
  have hP : P.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, by simp [P, hi]⟩
  have hN : N.Nonempty := by
    obtain ⟨i, hi⟩ := hneg
    exact ⟨i, by simp [N, hi]⟩
  obtain ⟨p, hp, hpmin⟩ := P.exists_min_image m hP
  obtain ⟨q, hq, hqmin⟩ := N.exists_min_image m hN
  have hzp : z p = 1 := (Finset.mem_filter.mp hp).2
  have hzq : z q = -1 := (Finset.mem_filter.mp hq).2
  have hmp : 0 < m p := by
    have hpnonneg := hm.1 p
    by_contra h
    have hpzero : m p = 0 := by omega
    have := hzero p hpzero
    omega
  have hmq : 0 < m q := by
    have hqnonneg := hm.1 q
    by_contra h
    have hqzero : m q = 0 := by omega
    have := hzero q hqzero
    omega
  have hleftNonneg : ∀ i, 0 ≤ shift m z (-m p) i := by
    intro i
    have hmi := hm.1 i
    rcases hternary i with hi | hi | hi
    · dsimp [shift]
      rw [hi]
      omega
    · dsimp [shift]
      rw [hi]
      omega
    · have hmin := hpmin i (by simp [P, hi])
      dsimp [shift]
      rw [hi]
      omega
  have hrightNonneg : ∀ i, 0 ≤ shift m z (m q) i := by
    intro i
    have hmi := hm.1 i
    rcases hternary i with hi | hi | hi
    · have hmin := hqmin i (by simp [N, hi])
      dsimp [shift]
      rw [hi]
      omega
    · dsimp [shift]
      rw [hi]
      omega
    · dsimp [shift]
      rw [hi]
      omega
  have hleftAdm : admissible n (shift m z (-m p)) := by
    refine ⟨hleftNonneg, ?_⟩
    rw [sum_shift, hsum, mul_zero, add_zero]
    exact hm.2
  have hrightAdm : admissible n (shift m z (m q)) := by
    refine ⟨hrightNonneg, ?_⟩
    rw [sum_shift, hsum, mul_zero, add_zero]
    exact hm.2
  have hleftSupport :
      (weightSupport (shift m z (-m p))).card < (weightSupport m).card :=
    support_lt_of_shift hm.1 hzero hmp (by simp [shift, hzp])
  have hrightSupport :
      (weightSupport (shift m z (m q))).card < (weightSupport m).card :=
    support_lt_of_shift hm.1 hzero hmq (by simp [shift, hzq])
  let L : ℤ := bilinear W m z + bilinear W z m
  by_cases hL : 0 ≤ L
  · refine ⟨m q, hrightAdm, ?_, hrightSupport⟩
    rw [energy_shift]
    change energy W m ≤ energy W m + m q * L + (m q) ^ 2 * energy W z
    have hlinear := mul_nonneg hmq.le hL
    have hquadratic := mul_nonneg (sq_nonneg (m q)) hcurvature
    linarith
  · refine ⟨-m p, hleftAdm, ?_, hleftSupport⟩
    rw [energy_shift]
    change energy W m ≤ energy W m + (-m p) * L + (-m p) ^ 2 * energy W z
    have hL' : L ≤ 0 := by omega
    have hlinear := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hmp.le) hL'
    have hquadratic := mul_nonneg (sq_nonneg (-m p)) hcurvature
    linarith

/-- Every nontrivial feasible ternary direction has strictly negative curvature
at a maximum of minimum support. -/
theorem no_convex_direction {n : ℕ} {W : V → V → ℤ} {m z : V → ℤ}
    (hopt : IsOptimal n W m)
    (hternary : ∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1)
    (hsum : ∑ i, z i = 0)
    (hzero : ∀ i, m i = 0 → z i = 0)
    (hpos : ∃ i, z i = 1) (hneg : ∃ i, z i = -1) :
    energy W z < 0 := by
  by_contra h
  have hcurvature : 0 ≤ energy W z := by omega
  obtain ⟨t, ht, he, hs⟩ := exists_support_reducing_shift
    hopt.admissible hternary hsum hzero hpos hneg hcurvature
  have heq : energy W (shift m z t) = energy W m :=
    le_antisymm (hopt.maximal _ ht) he
  have hminimal := hopt.minimal _ ht heq
  omega

variable [DecidableEq V]

/-- A unit coordinate vector. -/
def basis (a : V) : V → ℤ := fun i => if i = a then 1 else 0

@[simp] theorem sum_basis (a : V) : ∑ i, basis a i = 1 := by
  simp [basis]

theorem bilinear_basis_left (W : V → V → ℤ) (a : V) (m : V → ℤ) :
    bilinear W (basis a) m = rowWeight W m a := by
  unfold bilinear
  rw [Finset.sum_eq_single a]
  · simp [basis, rowWeight]
  · intro b _ hba
    simp [basis, hba]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

theorem bilinear_basis_right {W : V → V → ℤ}
    (hW : ∀ i j, W i j = W j i) (m : V → ℤ) (a : V) :
    bilinear W m (basis a) = rowWeight W m a := by
  rw [bilinear_symm hW, bilinear_basis_left]

@[simp] theorem bilinear_basis_basis (W : V → V → ℤ) (a b : V) :
    bilinear W (basis a) (basis b) = W a b := by
  rw [bilinear_basis_left]
  simp [rowWeight, basis, mul_ite]

/-- Direction of a unit transfer from `a` to `b`. -/
def unitDirection (a b : V) : V → ℤ := basis b - basis a

@[simp] theorem sum_unitDirection (a b : V) : ∑ i, unitDirection a b i = 0 := by
  simp [unitDirection, Pi.sub_apply, Finset.sum_sub_distrib]

omit [Fintype V] in
theorem unitDirection_ternary (a b : V) (i : V) :
    unitDirection a b i = -1 ∨ unitDirection a b i = 0 ∨
      unitDirection a b i = 1 := by
  simp only [unitDirection, Pi.sub_apply, basis]
  split_ifs <;> norm_num

theorem energy_unitDirection {W : V → V → ℤ}
    (hW : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0) (a b : V) :
    energy W (unitDirection a b) = -2 * W a b := by
  simp only [energy, unitDirection, bilinear_sub_left, bilinear_sub_right,
    bilinear_basis_basis, hdiag]
  rw [hW b a]
  ring

/-- The exact doubled change under an arbitrary integral transfer. -/
theorem energy_transfer {W : V → V → ℤ}
    (hW : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (m : V → ℤ) (a b : V) (t : ℤ) :
    energy W (shift m (unitDirection a b) t) = energy W m +
      2 * t * (rowWeight W m b - rowWeight W m a) - 2 * t ^ 2 * W a b := by
  have hl : bilinear W m (unitDirection a b) =
      rowWeight W m b - rowWeight W m a := by
    rw [unitDirection, bilinear_sub_right, bilinear_basis_right hW,
      bilinear_basis_right hW]
  have hr : bilinear W (unitDirection a b) m =
      rowWeight W m b - rowWeight W m a := by
    rw [unitDirection, bilinear_sub_left, bilinear_basis_left, bilinear_basis_left]
  rw [energy_shift, hl, hr, energy_unitDirection hW hdiag]
  ring

theorem energy_transfer_one {W : V → V → ℤ}
    (hW : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (m : V → ℤ) (a b : V) :
    energy W (shift m (unitDirection a b) 1) = energy W m +
      2 * (rowWeight W m b - rowWeight W m a) - 2 * W a b := by
  simpa using energy_transfer hW hdiag m a b 1

/-- A donor of positive integer weight can always give one unit. -/
theorem admissible_transfer_one {n : ℕ} {m : V → ℤ}
    (hm : admissible n m) {a b : V} (hab : a ≠ b) (ha : 0 < m a) :
    admissible n (shift m (unitDirection a b) 1) := by
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hia : i = a
    · subst i
      simp only [shift, unitDirection, Pi.sub_apply, basis,
        ite_eq_right hab, one_mul, zero_sub]
      omega
    · by_cases hib : i = b
      · subst i
        have hmb := hm.1 b
        simp only [shift, unitDirection, Pi.sub_apply, basis,
          ite_eq_right hab.symm, one_mul, sub_zero]
        omega
      · have hmi := hm.1 i
        simpa [shift, unitDirection, basis, hia, hib] using hmi
  · rw [sum_shift, sum_unitDirection, mul_zero, add_zero]
    exact hm.2

/-- The signed direction used for a path or two disjoint edges. -/
def fourDirection (a b c d : V) : V → ℤ := basis a + basis b - basis c - basis d

@[simp] theorem sum_fourDirection (a b c d : V) :
    ∑ i, fourDirection a b c d i = 0 := by
  simp [fourDirection, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

/-- Its curvature is determined by six matrix entries. -/
theorem energy_fourDirection {W : V → V → ℤ}
    (hW : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (a b c d : V) :
    energy W (fourDirection a b c d) =
      2 * (W a b + W c d - W a c - W a d - W b c - W b d) := by
  simp only [energy, fourDirection, bilinear_add_left, bilinear_add_right,
    bilinear_sub_left, bilinear_sub_right, bilinear_basis_basis, hdiag]
  simp only [hW b a, hW c a, hW d a, hW c b, hW d b, hW d c]
  ring

omit [Fintype V] in
theorem fourDirection_ternary {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (i : V) :
    fourDirection a b c d i = -1 ∨ fourDirection a b c d i = 0 ∨
      fourDirection a b c d i = 1 := by
  by_cases hia : i = a
  · subst i
    simp [fourDirection, basis, hab, hac, had]
  · by_cases hib : i = b
    · subst i
      simp [fourDirection, basis, hab.symm, hbc, hbd]
    · by_cases hic : i = c
      · subst i
        simp [fourDirection, basis, hac.symm, hbc.symm, hcd]
      · by_cases hid : i = d
        · subst i
          simp [fourDirection, basis, had.symm, hbd.symm, hcd.symm]
        · simp [fourDirection, basis, hia, hib, hic, hid]

end Lollipop
