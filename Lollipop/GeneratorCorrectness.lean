module

public import Lollipop.GeometrySolution
public import Lollipop.GeneratorSearch
public import Lollipop.GeneratorIntersections

@[expose] public section

noncomputable section

namespace Lollipop.Generator

open Function Filter Set Topology
open Lollipop.Geometry

/-- The tangent parameter of the rotation with half-angle tangent `1 / k`. -/
def tangentParameter (k : ℕ) : ℝ :=
  let t := 1 / (k : ℝ)
  2 * t / (1 - t ^ 2)

def copy (i : Fin 4) (k : ℕ) : Geometry.Lollipop :=
  tiltedCopy (baseLollipop i) (tangentParameter k)

private theorem halfAngle_bounds {k : ℕ} (hk : 16 ≤ k) :
    0 ≤ (1 / (k : ℝ)) ∧ 0 < 1 - (1 / (k : ℝ)) ^ 2 := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hp : 0 ≤ 1 / (k : ℝ) := by positivity
  have hk₀ : (0 : ℝ) < k := zero_lt_one.trans hk'
  have hlt : 1 / (k : ℝ) < 1 := (div_lt_iff₀ hk₀).mpr (by simpa only [one_mul])
  exact ⟨hp, by nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < 1 + 1 / (k : ℝ))]⟩

theorem tangentParameter_injOn : Set.InjOn tangentParameter (Set.Ici 16) := by
  intro k hk l hl heq
  change 16 ≤ k at hk
  change 16 ≤ l at hl
  let t : ℝ := 1 / (k : ℝ)
  let u : ℝ := 1 / (l : ℝ)
  have ht : 0 ≤ t ∧ 0 < 1 - t ^ 2 := halfAngle_bounds hk
  have hu : 0 ≤ u ∧ 0 < 1 - u ^ 2 := halfAngle_bounds hl
  change 2 * t / (1 - t ^ 2) = 2 * u / (1 - u ^ 2) at heq
  have he := (div_eq_div_iff ht.2.ne' hu.2.ne').mp heq
  have hprod : 2 * (t - u) * (1 + t * u) = 0 := by
    calc
      _ = 2 * t * (1 - u ^ 2) - 2 * u * (1 - t ^ 2) := by ring
      _ = 0 := sub_eq_zero.mpr he
  have hpositive : 0 < 2 * (1 + t * u) := by positivity
  have htu : t = u := by
    have hzero : (t - u) * (2 * (1 + t * u)) = 0 := by linarith only [hprod]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hpositive.ne')
  change 1 / (k : ℝ) = 1 / (l : ℝ) at htu
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hl₀ : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  have hkl : (l : ℝ) = (k : ℝ) := by
    simpa only [one_mul] using (div_eq_div_iff hk₀ hl₀).mp htu
  exact_mod_cast hkl.symm

theorem tendsto_copy (i : Fin 4) : Tendsto (copy i) atTop (nhds (baseLollipop i)) := by
  have hf : ContinuousAt (fun t : ℝ => 2 * t / (1 - t ^ 2)) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have ht : Tendsto tangentParameter atTop (nhds 0) := by
    change Tendsto ((fun t : ℝ => 2 * t / (1 - t ^ 2)) ∘ fun n : ℕ => 1 / (n : ℝ))
      atTop (nhds 0)
    simpa only [mul_zero, zero_div] using hf.tendsto.comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  change Tendsto (tiltedCopy (baseLollipop i) ∘ tangentParameter) atTop (nhds (baseLollipop i))
  simpa only [tiltedCopy_zero] using
    (continuous_tiltedCopy (baseLollipop i)).continuousAt.tendsto.comp ht

/-- Cartesian form of the rotation evaluated by the generator. -/
def rationalRotation (u : Point) (t : ℝ) : Point :=
  (((1 - t ^ 2) * u.1 - (2 * t) * u.2) / (1 + t ^ 2),
   ((1 - t ^ 2) * u.2 + (2 * t) * u.1) / (1 + t ^ 2))

theorem copy_direction (i : Fin 4) {k : ℕ} (hk : 16 ≤ k) :
    (copy i k).direction = rationalRotation (baseLollipop i).direction (1 / (k : ℝ)) := by
  let t : ℝ := 1 / (k : ℝ)
  have hden : 0 < 1 - t ^ 2 := (halfAngle_bounds hk).2
  have hplus : 0 < 1 + t ^ 2 := by positivity
  have hroot : Real.sqrt (1 + (2 * t / (1 - t ^ 2)) ^ 2) =
      (1 + t ^ 2) / (1 - t ^ 2) := by
    rw [← Real.sqrt_sq (div_nonneg hplus.le hden.le)]
    congr 1
    field_simp
    ring
  change tiltDirection (baseLollipop i).direction (2 * t / (1 - t ^ 2)) =
    rationalRotation (baseLollipop i).direction t
  apply Prod.ext <;> dsimp [tiltDirection, rationalRotation] <;> rw [hroot] <;>
    field_simp

/-- The generator keeps the point halfway from the seed center to its anchor fixed. -/
theorem copy_center (i : Fin 4) (k : ℕ) :
    (copy i k).center =
      ((baseLollipop i).center.1 +
          (baseLollipop i).radius / 2 *
            ((baseLollipop i).direction.1 - (copy i k).direction.1),
       (baseLollipop i).center.2 +
          (baseLollipop i).radius / 2 *
            ((baseLollipop i).direction.2 - (copy i k).direction.2)) := by
  apply Prod.ext <;> dsimp [copy, tiltedCopy, pivotCopy, clonePivot] <;> ring

theorem copy_radius (i : Fin 4) (k : ℕ) : (copy i k).radius = (baseLollipop i).radius := rfl

private theorem sevenPair_swap {A B : Geometry.Lollipop} (h : SevenPairCondition A B) :
    SevenPairCondition B A := by
  have hsquare : (B.radius - A.radius) ^ 2 = (A.radius - B.radius) ^ 2 := by ring
  refine ⟨⟨?_, ?_⟩, h.2.1.symm, h.2.2.2, h.2.2.1⟩
  · simpa only [hsquare, sqDist_comm B.center A.center] using h.1.1
  · simpa only [sqDist_comm B.center A.center, add_comm B.radius A.radius] using h.1.2

theorem basePair_swap {i j : Fin 4} {A B : Geometry.Lollipop}
    (h : BasePairCondition i j A B) : BasePairCondition j i B A := by
  by_cases h01 : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h01
    simpa [BasePairCondition] using h
  by_cases h10 : i = 1 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h10
    simpa [BasePairCondition] using h
  have h' : SevenPairCondition A B := by simpa [BasePairCondition, h01, h10] using h
  have h01' : ¬(j = 0 ∧ i = 1) := fun he => h10 ⟨he.2, he.1⟩
  have h10' : ¬(j = 1 ∧ i = 0) := fun he => h01 ⟨he.2, he.1⟩
  simpa only [BasePairCondition, ite_eq_right h01', ite_eq_right h10'] using sevenPair_swap h'

def family {n : ℕ} (color : Fin n → Fin 4) (denominator : Fin n → ℕ) :
    Fin n → Geometry.Lollipop := fun j => copy (color j) (denominator j)

def pairPoints {n : ℕ} (A : Fin n → Geometry.Lollipop) : Set Point :=
  ⋃ i, ⋃ j, if i = j then ∅ else carrier (A i) ∩ carrier (A j)

theorem mem_pairPoints_of_mem {n : ℕ} {A : Fin n → Geometry.Lollipop} {i j : Fin n}
    (hij : i ≠ j) {p : Point} (hi : p ∈ carrier (A i)) (hj : p ∈ carrier (A j)) :
    p ∈ pairPoints A := by
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, by simpa [hij] using And.intro hi hj⟩⟩

def compatible {n : ℕ} (color : Fin n → Fin 4) (d : Fin n → ℕ) (i : Fin 4) (k : ℕ) : Prop :=
  (∀ j, i ≠ j → BasePairCondition i j (copy i k) (baseLollipop j)) ∧
    (∀ j, i ≠ color j → BasePairCondition i (color j) (copy i k) (family color d j))

def clears {n : ℕ} (color : Fin n → Fin 4) (d : Fin n → ℕ) (i : Fin 4) (k : ℕ) : Prop :=
  ∀ p ∈ pairPoints (family color d), p ∉ carrier (copy i k)

structure Prefix {n : ℕ} (color : Fin n → Fin 4) (d : Fin n → ℕ) (next : ℕ) : Prop where
  next_ge : 16 ≤ next
  denominator_ge : ∀ j, 16 ≤ d j
  denominator_lt : ∀ j, d j < next
  distinct : Injective d
  bases : ∀ i j, color i ≠ j →
    BasePairCondition (color i) j (family color d i) (baseLollipop j)
  copies : ∀ i j, color i ≠ color j →
    BasePairCondition (color i) (color j) (family color d i) (family color d j)
  noTriple : NoTripleCarriers (family color d)

theorem Prefix.pair_count {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) (i j : Fin n) (hij : i ≠ j) :
    (carrier (family c d i) ∩ carrier (family c d j)).encard =
      if c i = c j then 4
      else if (c i = 0 ∧ c j = 1) ∨ (c i = 1 ∧ c j = 0) then 5 else 7 := by
  by_cases hc : c i = c j
  · rw [ite_eq_left hc]
    change (carrier (copy (c i) (d i)) ∩ carrier (copy (c j) (d j))).encard = 4
    rw [← hc]
    apply tiltedCopy_pair_crossings
    exact fun he => hij (h.distinct (tangentParameter_injOn (h.denominator_ge i)
      (h.denominator_ge j) he))
  · rw [ite_eq_right hc]
    exact (h.copies i j hc).encard_eq

theorem Prefix.finite_pair {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) (i j : Fin n) (hij : i ≠ j) :
    (carrier (family c d i) ∩ carrier (family c d j)).Finite := by
  apply Set.finite_of_encard_le_coe (k := 7)
  rw [h.pair_count i j hij]
  split_ifs <;> norm_num

theorem Prefix.finite_points {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) : (pairPoints (family c d)).Finite := by
  apply Set.finite_iUnion
  intro i
  apply Set.finite_iUnion
  intro j
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using h.finite_pair i j hij

private theorem eventually_compatible_with {i j : Fin 4} {B : Geometry.Lollipop}
    (h : BasePairCondition i j (baseLollipop i) B) :
    ∀ᶠ k in atTop, BasePairCondition i j (copy i k) B := by
  have hg : Tendsto (fun k => (copy i k, B)) atTop (nhds (baseLollipop i, B)) :=
    (tendsto_copy i).prodMk_nhds tendsto_const_nhds
  exact hg.eventually ((isOpen_basePairCondition i j).mem_nhds h)

theorem Prefix.eventually_compatible {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) (i : Fin 4) : ∀ᶠ k in atTop, compatible c d i k := by
  apply Eventually.and
  · apply Filter.eventually_all.2
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hn => False.elim (hn hij))
    · exact (eventually_compatible_with (base_pair_condition i j hij)).mono (fun _ hp _ => hp)
  · apply Filter.eventually_all.2
    intro j
    by_cases hij : i = c j
    · exact Eventually.of_forall (fun _ hn => False.elim (hn hij))
    · exact (eventually_compatible_with (basePair_swap (h.bases j i (Ne.symm hij)))).mono
        (fun _ hp _ => hp)

theorem Prefix.eventually_clears {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) (i : Fin 4) : ∀ᶠ k in atTop, clears c d i k := by
  let bad : Set ℝ := ⋃ p ∈ pairPoints (family c d),
    {t | p ∈ carrier (tiltedCopy (baseLollipop i) t)}
  have hbad : bad.Finite := h.finite_points.biUnion (fun p _ => finite_carrier_hit_parameters _ p)
  let badDenominators : Set ℕ := {k | 16 ≤ k ∧ tangentParameter k ∈ bad}
  have hfinite : badDenominators.Finite :=
    hbad.of_injOn (fun _ hk => hk.2) (tangentParameter_injOn.mono (fun _ hk => hk.1))
  obtain ⟨upper, hupper⟩ := hfinite.bddAbove
  refine eventually_atTop.2 ⟨max 16 (upper + 1), fun k hk => ?_⟩
  intro p hp hmem
  have hkn : k ∈ badDenominators :=
    ⟨(le_max_left _ _).trans hk, Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, hmem⟩⟩⟩
  have := hupper hkn
  omega

private theorem noTriple_cons {n : ℕ} (A : Fin n → Geometry.Lollipop) (X : Geometry.Lollipop)
    (h : NoTripleCarriers A) (hf : ∀ p ∈ pairPoints A, p ∉ carrier X) :
    NoTripleCarriers (Fin.cons X A) := by
  intro i j k hij hik hjk p hi hj hk
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact hij rfl
    | succ j =>
      cases k using Fin.cases with
      | zero => exact hik rfl
      | succ k => exact hf p (mem_pairPoints_of_mem (fun he => hjk (congrArg Fin.succ he)) hj hk) hi
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact hjk rfl
      | succ k => exact hf p (mem_pairPoints_of_mem (fun he => hik (congrArg Fin.succ he)) hi hk) hj
    | succ j =>
      cases k using Fin.cases with
      | zero => exact hf p (mem_pairPoints_of_mem (fun he => hij (congrArg Fin.succ he)) hi hj) hk
      | succ k =>
        exact h i j k (fun he => hij (congrArg Fin.succ he)) (fun he => hik (congrArg Fin.succ he))
          (fun he => hjk (congrArg Fin.succ he)) p hi hj hk

/-- An accepted candidate preserves the crossing table and triple-point exclusion. -/
theorem Prefix.push {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (h : Prefix c d next) {i : Fin 4} {k : ℕ} (hk : next ≤ k)
    (hc : compatible c d i k) (hf : clears c d i k) :
    Prefix (Fin.cons i c) (Fin.cons k d) (k + 1) := by
  refine ⟨h.next_ge.trans (hk.trans (Nat.le_succ _)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact h.next_ge.trans hk
    | succ j => exact h.denominator_ge j
  · intro j
    cases j using Fin.cases with
    | zero => exact Nat.lt_succ_self _
    | succ j => exact (h.denominator_lt j).trans (Nat.lt_succ_of_le hk)
  · intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · exact False.elim ((ne_of_lt ((h.denominator_lt _).trans_le hk)) hab.symm)
    · exact False.elim ((ne_of_lt ((h.denominator_lt _).trans_le hk)) hab)
    · exact congrArg Fin.succ (h.distinct hab)
  · intro a j haj
    cases a using Fin.cases with
    | zero => exact hc.1 j haj
    | succ a => exact h.bases a j haj
  · intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact False.elim (hab rfl)
    · exact hc.2 _ hab
    · exact basePair_swap (hc.2 _ (Ne.symm hab))
    · exact h.copies _ _ hab
  · have hfamily : family (Fin.cons i c) (Fin.cons k d) = Fin.cons (copy i k) (family c d) := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [hfamily]
    exact noTriple_cons (family c d) (copy i k) h.noTriple hf

/-- A finite execution of the placement loop. The most recent copy is at index zero. -/
inductive Run : {n : ℕ} → (Fin n → Fin 4) → (Fin n → ℕ) → ℕ → Prop
  | empty (c : Fin 0 → Fin 4) (d : Fin 0 → ℕ) : Run c d 16
  | push {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next k : ℕ} {i : Fin 4}
      (earlier : Run c d next) (chosen : Search (compatible c d i) (clears c d i) next k) :
      Run (Fin.cons i c) (Fin.cons k d) (k + 1)

theorem Run.prefix {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next : ℕ}
    (r : Run c d next) : Prefix c d next := by
  induction r with
  | empty c d =>
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro j <;> exact Fin.elim0 j
  | push _ chosen ih => exact ih.push chosen.result.1 chosen.result.2.1 chosen.result.2.2

/-- The placement loop terminates for any finite order of the requested cluster labels. -/
theorem run_terminates (n : ℕ) : ∀ c : Fin n → Fin 4, ∃ d next, Run c d next := by
  induction n with
  | zero => intro c; exact ⟨Fin.elim0, 16, .empty c _⟩
  | succ n ih =>
    intro c
    obtain ⟨d, next, earlier⟩ := ih (Fin.tail c)
    have h := earlier.prefix
    obtain ⟨bound, hbound⟩ := eventually_atTop.1
      ((h.eventually_compatible (c 0)).and (h.eventually_clears (c 0)))
    obtain ⟨k, chosen⟩ := Search.terminates (show 0 < next by have := h.next_ge; omega) hbound
    exact ⟨Fin.cons k d, k + 1, Fin.cons_self_tail c ▸ Run.push earlier chosen⟩

def optimalSizes (n : ℕ) : Fin 4 → ℕ :=
  let p := _root_.Lollipop.optimalWeights n
  ![p.1, p.2.1, p.2.2.1, p.2.2.2]

/-- Every completed run with the selected sizes attains the exact region maximum. -/
theorem Run.optimal {n : ℕ} {d : Fin n → ℕ} {next : ℕ}
    (e : Fin n ≃ _root_.Lollipop.ClusterVertex (optimalSizes n))
    (r : Run (fun i => (e i).1) d next) :
    let A := family (fun i => (e i).1) d
    Finite (Regions A) ∧ Nat.card (Regions A) = regionFormula n := by
  let c : Fin n → Fin 4 := fun i => (e i).1
  let A := family c d
  have h := r.prefix
  have hcount := cluster_table_total A c h.pair_count
  have hscore : _root_.Lollipop.sigma (_root_.Lollipop.clusterTemplateLeft.comap c)
      (_root_.Lollipop.clusterTemplateRight.comap c) = _root_.Lollipop.graphBound n := by
    change _root_.Lollipop.sigma ((_root_.Lollipop.clusterLeft (optimalSizes n)).comap e)
      ((_root_.Lollipop.clusterRight (optimalSizes n)).comap e) = _
    rw [_root_.Lollipop.sigma_relabel, _root_.Lollipop.cluster_sigma]
    simpa [optimalSizes] using _root_.Lollipop.optimalWeights_score n
  rw [hscore] at hcount
  have hregions := actual_regions_eq_totalCrossings_all A h.finite_pair h.noTriple
  rw [hcount] at hregions
  refine ⟨finite_regions A, hregions.trans ?_⟩
  rw [← _root_.Lollipop.region_allowance_eq_formula n]
  omega

/-- For every input the placement loop terminates and returns an attaining arrangement. -/
theorem generator_correct (n : ℕ) :
    ∃ (e : Fin n ≃ _root_.Lollipop.ClusterVertex (optimalSizes n)) (d : Fin n → ℕ) (next : ℕ),
      Run (fun i => (e i).1) d next ∧
        Nat.card (Regions (family (fun i => (e i).1) d)) = regionFormula n := by
  have hcard : Fintype.card (_root_.Lollipop.ClusterVertex (optimalSizes n)) = n := by
    rw [_root_.Lollipop.clusterVertex_card]
    simpa [optimalSizes] using _root_.Lollipop.optimalWeights_sum n
  let e := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨d, next, r⟩ := run_terminates n (fun i => (e i).1)
  exact ⟨e, d, next, r, (r.optimal e).2⟩

end Lollipop.Generator
