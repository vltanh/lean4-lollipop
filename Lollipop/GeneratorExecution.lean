module

public import Lollipop.GeneratorCorrectness

@[expose] public section

namespace Lollipop.Generator

open _root_.Lollipop.Geometry

private theorem lollipop_eq_of_data {A B : Geometry.Lollipop}
    (hcenter : A.center = B.center) (hradius : A.radius = B.radius)
    (hdirection : A.direction = B.direction) : A = B := by
  cases A
  cases B
  simp_all

@[simp] theorem realize_rationalBase (i : Fin 4) :
    (rationalBase i).realize = baseLollipop i := by
  apply lollipop_eq_of_data
  all_goals
    fin_cases i <;> norm_num [rationalBase, baseLollipop, RationalLollipop.realize]

private theorem rationalCopy_realize_direction (i : Fin 4) (k : ℕ) :
    (rationalCopy i k).realize.direction =
      rationalRotation (rationalBase i).realize.direction (1 / (k : ℝ)) := by
  apply Prod.ext
  all_goals
    dsimp [rationalCopy, rationalRotate, rationalRotation, RationalLollipop.realize]
    push_cast
    ring

private theorem rationalCopy_realize_center (i : Fin 4) (k : ℕ) :
    (rationalCopy i k).realize.center =
      ((rationalBase i).realize.center.1 + (rationalBase i).realize.radius / 2 *
          ((rationalBase i).realize.direction.1 - (rationalCopy i k).realize.direction.1),
        (rationalBase i).realize.center.2 + (rationalBase i).realize.radius / 2 *
          ((rationalBase i).realize.direction.2 - (rationalCopy i k).realize.direction.2)) := by
  apply Prod.ext
  all_goals
    dsimp [rationalCopy, RationalLollipop.realize]
    push_cast
    ring

/-- The rational copy evaluates to the Euclidean copy at each loop denominator. -/
theorem realize_rationalCopy (i : Fin 4) {k : ℕ} (hk : 16 ≤ k) :
    (rationalCopy i k).realize = copy i k := by
  have hdir : (rationalCopy i k).realize.direction = (copy i k).direction := by
    rw [rationalCopy_realize_direction, realize_rationalBase, copy_direction i hk]
  refine lollipop_eq_of_data ?_ ?_ hdir
  · rw [rationalCopy_realize_center, realize_rationalBase, hdir, copy_center]
  · rw [copy_radius, ← realize_rationalBase i]
    rfl

open Finset
open scoped Classical

theorem rationalCompatible_iff {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ}
    {i : Fin 4} {k : ℕ} (hk : 16 ≤ k) (hd : ∀ j, 16 ≤ d j) :
    rationalCompatible c d i k = true ↔ compatible c d i k := by
  simp only [rationalCompatible, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, decide_eq_true_eq, strictCrossPair_eq_true_iff,
    realize_rationalCopy i hk, realize_rationalBase, rationalFamily, realize_rationalCopy _ (hd _),
    compatible, family]
  have guard (p q : Prop) : p ∨ q ↔ (¬ p → q) := by tauto
  simp only [guard]

/-- Appending the new pair records to the old cache gives the same records up to order. -/
theorem pairCache_push {n : ℕ} (A : Fin n → RationalLollipop) (X : RationalLollipop) :
    (pairCache A ++ (List.finRange n).flatMap (fun j => pairRecords X (A j))).Perm
      (pairCache (Fin.cons X A)) := by
  have hcache : pairCache (Fin.cons X A) =
      (List.finRange n).flatMap (fun j => pairRecords X (A j)) ++ pairCache A := by
    simp [pairCache, List.finRange_succ, List.flatMap_map]
  rw [hcache]
  exact List.perm_append_comm

theorem Prefix.pair_regular {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) (i j : Fin n) (hij : i ≠ j) :
    let A := family c d i
    let B := family c d j
    StrictCircleCrossing A B ∧ stemDet A B ≠ 0 ∧
      radialPoint A A.radius ∉ carrier B ∧ radialPoint B B.radius ∉ carrier A := by
  by_cases hc : c i = c j
  · have ht : tangentParameter (d i) ≠ tangentParameter (d j) := fun he =>
      hij (h.distinct (tangentParameter_injOn (h.denominator_ge i) (h.denominator_ge j) he))
    simp only [family, copy, ← hc]
    exact ⟨Geometry.Generator.tiltedCopy_strictCircleCrossing _ ht,
      Geometry.Generator.tiltedCopy_stemDet_ne _ ht,
      Geometry.Generator.tiltedCopy_anchor_avoids _ ht,
      Geometry.Generator.tiltedCopy_anchor_avoids _ ht.symm⟩
  · exact Geometry.Generator.crossCluster_nondegenerate (h.copies i j hc)

private theorem Prefix.rational_realize {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) (i : Fin n) :
    (rationalFamily c d i).realize = family c d i :=
  realize_rationalCopy (c i) (h.denominator_ge i)

theorem Prefix.cache_meets_iff {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) (C : RationalLollipop) :
    (pairCache (rationalFamily c d)).any (contains C) = true ↔
      ∃ p ∈ pairPoints (family c d), p ∈ carrier C.realize := by
  simp only [pairCache, List.any_flatMap, List.any_eq_true, List.mem_finRange, true_and]
  have check (i j : Fin n) (hij : i < j) :
      (pairRecords (rationalFamily c d i) (rationalFamily c d j)).any (contains C) = true ↔
        ∃ p ∈ carrier (family c d i) ∩ carrier (family c d j), p ∈ carrier C.realize := by
    obtain ⟨hc, hd, _, _⟩ := h.pair_regular i j hij.ne
    rw [← h.rational_realize i, ← h.rational_realize j] at hc hd
    simpa only [h.rational_realize] using pairRecords_any_contains_iff C hc hd
  constructor
  · rintro ⟨i, j, hj⟩
    by_cases hij : i < j
    · rw [ite_eq_left hij] at hj
      obtain ⟨p, hp, hC⟩ := (check i j hij).mp (List.any_eq_true.mpr hj)
      exact ⟨p, mem_pairPoints_of_mem hij.ne hp.1 hp.2, hC⟩
    · simp [hij] at hj
  · rintro ⟨p, hp, hC⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_right hij.ne] at hj
      refine ⟨i, j, ?_⟩
      rw [ite_eq_left hij]
      exact List.any_eq_true.mp ((check i j hij).2 ⟨p, hj, hC⟩)
    · simp at hj
    · rw [ite_eq_right hji.ne'] at hj
      refine ⟨j, i, ?_⟩
      rw [ite_eq_left hji]
      exact List.any_eq_true.mp ((check j i hji).2 ⟨p, ⟨hj.2, hj.1⟩, hC⟩)

theorem Prefix.rationalClears_iff {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) {i : Fin 4} {k : ℕ} (hk : 16 ≤ k) :
    rationalClears c d i k = true ↔ clears c d i k := by
  simp only [rationalClears, Bool.not_eq_true']
  rw [← Bool.not_eq_true, h.cache_meets_iff, realize_rationalCopy i hk]
  simp [clears]

private theorem sum_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange n), List.toFinset_finRange]

/-- The cached-record length is the sum of the cardinalities of the pair intersections. -/
theorem Prefix.cache_length {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) :
    (pairCache (rationalFamily c d)).length = totalCrossings (family c d) := by
  simp only [pairCache, List.length_flatMap, sum_finRange, totalCrossings]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · obtain ⟨hc, hd, hi, hj⟩ := h.pair_regular i j hij.ne
    rw [← h.rational_realize i, ← h.rational_realize j] at hc hd hi hj
    have he := congrArg ENat.toNat (pairRecords_length hc hd hi hj)
    simpa only [ite_eq_left hij, ENat.toNat_natCast, ← Set.ncard_def, h.rational_realize] using he
  · simp [hij]

/-- The pair-size guard succeeds for the records produced from a valid prefix. -/
theorem Prefix.pair_record_count {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) (i j : Fin n) (hij : i ≠ j) :
    (pairRecords (rationalFamily c d i) (rationalFamily c d j)).length =
      if c i = c j then 4
      else if (c i = 0 ∧ c j = 1) ∨ (c i = 1 ∧ c j = 0) then 5 else 7 := by
  obtain ⟨hc, hd, hi, hj⟩ := h.pair_regular i j hij
  rw [← h.rational_realize i, ← h.rational_realize j] at hc hd hi hj
  have he := pairRecords_length hc hd hi hj
  rw [h.rational_realize i, h.rational_realize j, h.pair_count i j hij] at he
  split_ifs at * <;> exact_mod_cast he

theorem Prefix.guard_equivalence {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) (i : Fin 4) (k : ℕ) (hk : next ≤ k) :
    (compatible c d i k ↔ rationalCompatible c d i k = true) ∧
      (clears c d i k ↔ rationalClears c d i k = true) :=
  ⟨(rationalCompatible_iff (h.next_ge.trans hk) h.denominator_ge).symm,
    (h.rationalClears_iff (h.next_ge.trans hk)).symm⟩

theorem RationalRun.toRun {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (r : RationalRun c d next) : Run c d next := by
  induction r with
  | empty c d => exact .empty c d
  | @push _ _ _ _ _ i _ chosen earlier =>
    apply Run.push earlier
    apply chosen.transport
    intro k hk
    obtain ⟨hc, hf⟩ := earlier.prefix.guard_equivalence i k hk
    exact ⟨hc.symm, hf.symm⟩

theorem Run.toRationalRun {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (r : Run c d next) : RationalRun c d next := by
  induction r with
  | empty c d => exact .empty c d
  | @push _ _ _ _ _ i earlier chosen ih =>
    exact .push ih (chosen.transport (earlier.prefix.guard_equivalence i))

/-- The signed-integer formula used in the program agrees with the natural-number formula. -/
theorem regionFormula_integer (n : ℕ) :
    (regionFormula n : ℤ) = 97 * (n : ℤ) ^ 2 / 32 - n + 1 - _root_.Lollipop.correction n := by
  have hs : n ≤ n ^ 2 := by
    cases n with
    | zero => decide
    | succ n =>
      rw [pow_two]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n + 1) (Nat.succ_pos n)
  have hn : n ≤ 97 * n ^ 2 / 32 := by
    rw [_root_.Lollipop.ninetyseven_division]
    omega
  have hc : _root_.Lollipop.correction n ≤ 97 * n ^ 2 / 32 - n + 1 :=
    (_root_.Lollipop.correction_le_one n).trans (by omega)
  change ((97 * n ^ 2 / 32 - n + 1 - _root_.Lollipop.correction n : ℕ) : ℤ) = _
  rw [Nat.cast_sub hc, Nat.cast_add, Nat.cast_sub hn]
  norm_cast

/-- A completed rational run reports the actual maximum and returns a witness for it. -/
theorem RationalRun.correct {n : ℕ} {d : Fin n → ℕ} {next : ℕ}
    (e : Fin n ≃ _root_.Lollipop.ClusterVertex (optimalSizes n))
    (r : RationalRun (fun i => (e i).1) d next) :
    let c : Fin n → Fin 4 := fun i => (e i).1
    let A := fun i => (rationalFamily c d i).realize
    Finite (Regions A) ∧ Nat.card (Regions A) = regionFormula n ∧
      reportedRegions c d = regionFormula n := by
  let c : Fin n → Fin 4 := fun i => (e i).1
  have h := r.toRun.prefix
  have hreal : (fun i => (rationalFamily c d i).realize) = family c d :=
    funext h.rational_realize
  have hcount := actual_regions_eq_totalCrossings_all (family c d) h.finite_pair h.noTriple
  change Finite (Regions (fun i => (rationalFamily c d i).realize)) ∧
    Nat.card (Regions (fun i => (rationalFamily c d i).realize)) = regionFormula n ∧
      reportedRegions c d = regionFormula n
  rw [hreal]
  obtain ⟨hfinite, hmax⟩ := r.toRun.optimal e
  change Nat.card (Regions (family c d)) = regionFormula n at hmax
  refine ⟨hfinite, hmax, ?_⟩
  calc
    reportedRegions c d = n + 1 + totalCrossings (family c d) := by
      rw [reportedRegions, h.cache_length]
    _ = Nat.card (Regions (family c d)) := by rw [hcount]; omega
    _ = regionFormula n := hmax

/-- The rational placement algorithm terminates and is optimal for any order of the copies. -/
theorem rational_generator_correct (n : ℕ)
    (e : Fin n ≃ _root_.Lollipop.ClusterVertex (optimalSizes n)) :
    ∃ (d : Fin n → ℕ) (next : ℕ),
      let c : Fin n → Fin 4 := fun i => (e i).1
      let A := fun i => (rationalFamily c d i).realize
      RationalRun c d next ∧ Finite (Regions A) ∧ Nat.card (Regions A) = regionFormula n ∧
        reportedRegions c d = regionFormula n := by
  obtain ⟨d, next, r⟩ := run_terminates n (fun i => (e i).1)
  exact ⟨d, next, r.toRationalRun, r.toRationalRun.correct e⟩

end Lollipop.Generator
