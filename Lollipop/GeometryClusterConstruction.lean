module

public import Lollipop.GeometryClusterNeighborhood

@[expose] public section

noncomputable section

namespace Lollipop.Geometry

def NoTripleCarriers {V : Type*} (A : V → Lollipop) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ p : Point,
    p ∈ carrier (A i) → p ∈ carrier (A j) → p ∈ carrier (A k) → False

def AntipodesAvoid {V : Type*} (A : V → Lollipop) : Prop :=
  ∀ i j, i ≠ j → antipode (A i) ∉ carrier (A j)

theorem base_antipode_radius_ne (i j : Fin 4) (t : ℝ) :
    3 * (baseLollipop i).radius / 2 ≠ (tiltedCopy (baseLollipop j) t).radius := by
  fin_cases i <;> fin_cases j <;>
    norm_num [baseLollipop, tiltedCopy, pivotCopy]

/-- Finite induction constructs genuinely generic clusters. At each step
the new parameter avoids the old crossings and antipodes, as well as the
finitely many parameters whose moving antipode meets an old carrier. -/
theorem exists_cluster_parameters (ε : ℝ) (hpos : 0 < ε)
    (hε : ∀ i j : Fin 4, i ≠ j → ∀ s t : ℝ,
      s ∈ Set.Ioo (-ε) ε → t ∈ Set.Ioo (-ε) ε →
        BasePairCondition i j (tiltedCopy (baseLollipop i) s)
          (tiltedCopy (baseLollipop j) t))
    (n : ℕ) (c : Fin n → Fin 4) :
    ∃ t : Fin n → ℝ, (∀ i, t i ∈ Set.Ioo (-ε) ε) ∧ Function.Injective t ∧
      NoTripleCarriers (fun i => tiltedCopy (baseLollipop (c i)) (t i)) ∧
      AntipodesAvoid (fun i => tiltedCopy (baseLollipop (c i)) (t i)) := by
  classical
  induction n with
  | zero =>
      refine ⟨Fin.elim0, ?_, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      obtain ⟨t, ht, hinj, htriple, hanti⟩ := ih (fun i => c i.succ)
      let old : Fin n → Lollipop := fun i => tiltedCopy (baseLollipop (c i.succ)) (t i)
      let crossings : Set Point := ⋃ i : Fin n, ⋃ j : Fin n,
        if i = j then ∅ else carrier (old i) ∩ carrier (old j)
      have hcrossings : crossings.Finite := by
        apply Set.finite_iUnion
        intro i
        apply Set.finite_iUnion
        intro j
        by_cases hij : i = j
        · simp only [ite_eq_left hij]
          exact Set.finite_empty
        · simp only [ite_eq_right hij]
          exact finite_cluster_pair ε hε _ _ _ _ (ht i) (ht j)
            (fun h => hij (hinj h))
      let points : Set Point := crossings ∪ Set.range (fun i => antipode (old i))
      have hpoints : points.Finite := hcrossings.union (Set.finite_range _)
      let antiBad : Set ℝ := ⋃ i : Fin n,
        {s : ℝ | antipode (tiltedCopy (baseLollipop (c 0)) s) ∈ carrier (old i)}
      have hantiBad : antiBad.Finite := by
        apply Set.finite_iUnion
        intro i
        exact finite_antipode_hit_parameters _ _ (base_antipode_radius_ne _ _ _)
      let excluded : Set ℝ := Set.range t ∪ antiBad
      have hexcluded : excluded.Finite := (Set.finite_range t).union hantiBad
      obtain ⟨a, ha, hnew, havoid⟩ := exists_tiltedCopy_avoiding_finite
        (baseLollipop (c 0)) points hpoints excluded hexcluded (-ε) ε (by linarith)
      have hcross_mem (i j : Fin n) (hij : i ≠ j) (p : Point)
          (hi : p ∈ carrier (old i)) (hj : p ∈ carrier (old j)) : p ∈ points := by
        apply Or.inl
        apply Set.mem_iUnion.mpr
        refine ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
        simpa only [ite_eq_right hij, Set.mem_inter_iff] using And.intro hi hj
      refine ⟨Fin.cons a t, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ha
        | succ i => exact ht i
      · intro i j heq
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j =>
                exact False.elim (hnew (Or.inl ⟨j, heq.symm⟩))
        | succ i =>
            cases j using Fin.cases with
            | zero =>
                exact False.elim (hnew (Or.inl ⟨i, heq⟩))
            | succ j => exact congrArg Fin.succ (hinj heq)
      · intro i j k hij hik hjk p hi hj hk
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact hij rfl
            | succ j =>
                cases k using Fin.cases with
                | zero => exact hik rfl
                | succ k =>
                    exact havoid p (hcross_mem j k
                      (fun h => hjk (congrArg Fin.succ h)) p hj hk) hi
        | succ i =>
            cases j using Fin.cases with
            | zero =>
                cases k using Fin.cases with
                | zero => exact hjk rfl
                | succ k =>
                    exact havoid p (hcross_mem i k
                      (fun h => hik (congrArg Fin.succ h)) p hi hk) hj
            | succ j =>
                cases k using Fin.cases with
                | zero =>
                    exact havoid p (hcross_mem i j
                      (fun h => hij (congrArg Fin.succ h)) p hi hj) hk
                | succ k =>
                    exact htriple i j k (fun h => hij (congrArg Fin.succ h))
                      (fun h => hik (congrArg Fin.succ h))
                      (fun h => hjk (congrArg Fin.succ h)) p hi hj hk
      · intro i j hij hp
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact hij rfl
            | succ j => exact hnew (Or.inr (Set.mem_iUnion.mpr ⟨j, hp⟩))
        | succ i =>
            cases j using Fin.cases with
            | zero => exact havoid (antipode (old i)) (Or.inr ⟨i, rfl⟩) hp
            | succ j => exact hanti i j (fun h => hij (congrArg Fin.succ h)) hp

/-- Actual plane arrangements of arbitrary prescribed finite color sizes,
with no triple crossings and with safe antipodal cut points. -/
theorem exists_cluster_arrangement (n : ℕ) (c : Fin n → Fin 4) :
    ∃ A : Fin n → Lollipop, NoTripleCarriers A ∧ AntipodesAvoid A ∧
      (∀ i j, i ≠ j →
        radialPoint (A i) (A i).radius ∉ carrier (A j)) ∧
      (∀ i j, i ≠ j →
        (carrier (A i) ∩ carrier (A j)).encard =
          if c i = c j then 4
          else if (c i = 0 ∧ c j = 1) ∨ (c i = 1 ∧ c j = 0) then 5 else 7) := by
  obtain ⟨ε, hpos, hε⟩ := exists_cluster_neighborhood
  obtain ⟨t, ht, hinj, htriple, hanti⟩ := exists_cluster_parameters ε hpos hε n c
  let A := fun i => tiltedCopy (baseLollipop (c i)) (t i)
  refine ⟨A, htriple, hanti, ?_, ?_⟩
  · intro i j hij
    by_cases hc : c i = c j
    · have htne : t i ≠ t j := fun h => hij (hinj h)
      change radialPoint (tiltedCopy (baseLollipop (c i)) (t i))
        (baseLollipop (c i)).radius ∉ carrier (tiltedCopy (baseLollipop (c j)) (t j))
      rw [← hc]
      apply pivotCopy_anchor_avoids
      exact fun h => htne (tiltDirection_injective _ (baseLollipop (c i)).direction_unit h)
    · have hp := hε (c i) (c j) hc (t i) (t j) (ht i) (ht j)
      unfold BasePairCondition at hp
      split_ifs at hp
      · exact anchor_avoids_of_strict_stems _ _ hp.2.1 hp.2.2.1.2.1
      · exact anchor_avoids_of_strict_stems _ _ hp.2.1.symm hp.2.2.2.2
      · exact anchor_avoids_of_strict_stems _ _ hp.2.1 hp.2.2.1.2.1
  · intro i j hij
    by_cases hc : c i = c j
    · rw [ite_eq_left hc]
      change (carrier (tiltedCopy (baseLollipop (c i)) (t i)) ∩
        carrier (tiltedCopy (baseLollipop (c j)) (t j))).encard = 4
      rw [← hc]
      exact tiltedCopy_pair_crossings _ _ _ (fun h => hij (hinj h))
    · rw [ite_eq_right hc]
      exact (hε (c i) (c j) hc (t i) (t j) (ht i) (ht j)).encard_eq

end Lollipop.Geometry
