module

public import Lollipop.PlaneArcInsertion

@[expose] public section

noncomputable section

namespace Lollipop.PlaneTopology

open Set Function
open scoped unitInterval

/-- The zero-length case is harmless when the segment's final point is
already present. This form lets initial and final tails use the same lemma. -/
theorem pathInterval_insertion_le_of_preconnected_intersection (K : Set ℂ)
    [Finite (ConnectedComponents (↥(Kᶜ)))] (hK : IsCompact K)
    {x y : ℂ} (γ : Path x y) (hγ : Injective γ)
    (a b : unitInterval) (hab : a ≤ b) (hb : γ b ∈ K)
    (hinter : IsPreconnected (K ∩ γ '' Set.Icc a b)) :
    Finite (ConnectedComponents (↥((K ∪ γ '' Set.Icc a b)ᶜ))) ∧
      Nat.card (ConnectedComponents (↥((K ∪ γ '' Set.Icc a b)ᶜ))) ≤
        Nat.card (ConnectedComponents (↥(Kᶜ))) := by
  by_cases heq : a = b
  · subst a
    have hset : K ∪ γ '' Set.Icc b b = K := by
      simp only [Set.Icc_self, Set.image_singleton]
      exact Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hb)
    rw [hset]
    exact ⟨inferInstance, le_rfl⟩
  · have hsub : Injective (γ.subpath a b) :=
      (Path.injective_subpath_iff hγ a b).mpr heq
    have hr := Path.range_subpath_of_le γ a b hab
    have hi : IsPreconnected (K ∩ Set.range (γ.subpath a b)) := by
      rwa [hr]
    have hresult := arc_insertion_le_of_preconnected_intersection K hK
      (γ.subpath a b) hsub hi
    rwa [hr] at hresult

/-- An interior point of a proper subpath has a parameter strictly between
the two cut parameters in the original path. -/
theorem subpath_interior_parameter {x y : ℂ} (γ : Path x y) (hγ : Injective γ)
    {a b : unitInterval} (hab : a < b) {p : ℂ}
    (hp : p ∈ γ.subpath a b '' Set.Ioo (0 : unitInterval) 1) :
    ∃ t : unitInterval, a < t ∧ t < b ∧ γ t = p := by
  have hsub : Injective (γ.subpath a b) :=
    (Path.injective_subpath_iff hγ a b).mpr hab.ne
  have hend := hp
  rw [← Path.range_sdiff_endpoints_eq_image_Ioo hsub] at hend
  have hr := hend.1
  rw [Path.range_subpath_of_le γ a b hab.le] at hr
  obtain ⟨t, ht, htp⟩ := hr
  have hta : t ≠ a := by
    intro he
    apply hend.2
    left
    exact htp.symm.trans (congrArg γ he)
  have htb : t ≠ b := by
    intro he
    apply hend.2
    right
    exact htp.symm.trans (congrArg γ he)
  exact ⟨t, lt_of_le_of_ne ht.1 (Ne.symm hta),
    lt_of_le_of_ne ht.2 htb, htp⟩

/-- Adding an injective path whose old intersection has `m` ordered interval
components creates at most `m - 1` regions. The initial and final tails
create no region; each of the intervening gaps creates at most one. -/
theorem arc_insertion_le_of_ordered_intervals (K : Set ℂ)
    [Finite (ConnectedComponents (↥(Kᶜ)))] (hK : IsCompact K)
    {x y : ℂ} (γ : Path x y) (hγ : Injective γ)
    (m : ℕ) (a b : Fin m → unitInterval)
    (hab : ∀ i, a i ≤ b i) (hgap : ∀ i j, i < j → b i < a j)
    (hcover : ∀ t : unitInterval, γ t ∈ K ↔ ∃ i, a i ≤ t ∧ t ≤ b i) :
    Finite (ConnectedComponents (↥((K ∪ Set.range γ)ᶜ))) ∧
      Nat.card (ConnectedComponents (↥((K ∪ Set.range γ)ᶜ))) ≤
        Nat.card (ConnectedComponents (↥(Kᶜ))) + (m - 1) := by
  classical
  cases m with
  | zero =>
      have hinter : K ∩ Set.range γ = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro p ⟨hp, t, rfl⟩
        obtain ⟨i, _⟩ := (hcover t).mp hp
        exact Fin.elim0 i
      have hresult := arc_insertion_le_of_preconnected_intersection K hK γ hγ
        (by rw [hinter]; exact isPreconnected_empty)
      simpa using hresult
  | succ n =>
      let P (i : Fin (n + 1)) : Set ℂ := K ∪ γ '' Set.Icc 0 (b i)
      have hcompact (i : Fin (n + 1)) : IsCompact (P i) :=
        hK.union (isCompact_Icc.image γ.continuous)
      have haK (i : Fin (n + 1)) : γ (a i) ∈ K :=
        (hcover (a i)).mpr ⟨i, le_rfl, hab i⟩
      have hbK (i : Fin (n + 1)) : γ (b i) ∈ K :=
        (hcover (b i)).mpr ⟨i, hab i, le_rfl⟩
      have hcovered (i : Fin (n + 1)) : γ '' Set.Icc (a i) (b i) ⊆ K := by
        rintro p ⟨t, ht, rfl⟩
        exact (hcover t).mpr ⟨i, ht⟩
      have hprefix : ∀ i : Fin (n + 1),
          Finite (ConnectedComponents (↥((P i)ᶜ))) ∧
            Nat.card (ConnectedComponents (↥((P i)ᶜ))) ≤
              Nat.card (ConnectedComponents (↥(Kᶜ))) + i.val := by
        intro i
        induction i using Fin.induction with
        | zero =>
            have hinter : K ∩ γ '' Set.Icc 0 (b 0) =
                γ '' Set.Icc (a 0) (b 0) := by
              apply Set.Subset.antisymm
              · rintro p ⟨hpK, t, ht, rfl⟩
                obtain ⟨j, hj⟩ := (hcover t).mp hpK
                have ha0 : a 0 ≤ t := by
                  by_cases hj0 : j = 0
                  · simpa only [hj0] using hj.1
                  · have h0j : (0 : Fin (n + 1)) < j :=
                      lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj0)
                    exact (hab 0).trans ((hgap 0 j h0j).le.trans hj.1)
                exact ⟨t, ⟨ha0, ht.2⟩, rfl⟩
              · intro p hp
                refine ⟨hcovered 0 hp, ?_⟩
                rcases hp with ⟨t, ht, rfl⟩
                exact ⟨t, ⟨unitInterval.nonneg t, ht.2⟩, rfl⟩
            have hi : IsPreconnected (K ∩ γ '' Set.Icc 0 (b 0)) := by
              rw [hinter]
              exact isPreconnected_Icc.image γ γ.continuous.continuousOn
            have hresult := pathInterval_insertion_le_of_preconnected_intersection
              K hK γ hγ 0 (b 0) (unitInterval.nonneg _) (hbK 0) hi
            simpa only [P, Fin.val_zero, Nat.add_zero] using hresult
        | succ i ih =>
            letI : Finite (ConnectedComponents (↥((P i.castSucc)ᶜ))) := ih.1
            have hg : b i.castSucc < a i.succ := hgap _ _ (by simp)
            have hsub : Injective (γ.subpath (b i.castSucc) (a i.succ)) :=
              (Path.injective_subpath_iff hγ _ _).mpr hg.ne
            have havoid : ∀ t ∈ Set.Ioo (0 : unitInterval) 1,
                γ.subpath (b i.castSucc) (a i.succ) t ∉ P i.castSucc := by
              intro t ht hp
              obtain ⟨u, hu₁, hu₂, hut⟩ := subpath_interior_parameter γ hγ hg ⟨t, ht, rfl⟩
              rw [← hut] at hp
              rcases hp with hpK | hpPrefix
              · obtain ⟨j, hj⟩ := (hcover u).mp hpK
                by_cases hji : j ≤ i.castSucc
                · have hbj : b j ≤ b i.castSucc := by
                    rcases hji.eq_or_lt with rfl | hjlt
                    · exact le_rfl
                    · exact (hgap j i.castSucc hjlt).le.trans (hab i.castSucc)
                  exact (not_le_of_gt hu₁) (hj.2.trans hbj)
                · have hnext : i.succ ≤ j := by
                    have : i.castSucc.val < j.val := lt_of_not_ge hji
                    simp only [Fin.val_castSucc] at this
                    change i.val + 1 ≤ j.val
                    omega
                  have haj : a i.succ ≤ a j := by
                    rcases hnext.eq_or_lt with rfl | hlt
                    · exact le_rfl
                    · exact (hab i.succ).trans (hgap i.succ j hlt).le
                  exact (not_le_of_gt hu₂) (haj.trans hj.1)
              · obtain ⟨v, hv, hvu⟩ := hpPrefix
                have hvu' : v = u := hγ hvu
                subst v
                exact (not_le_of_gt hu₁) hv.2
            have hresult := arc_insertion_le_add_one_of_interior_disjoint
              (P i.castSucc) (hcompact _).isClosed
              (γ.subpath (b i.castSucc) (a i.succ)) hsub
              (Or.inl (hbK _)) (Or.inl (haK _)) havoid
            have heq : P i.castSucc ∪
                Set.range (γ.subpath (b i.castSucc) (a i.succ)) = P i.succ := by
              rw [Path.range_subpath_of_le γ _ _ hg.le]
              apply Set.Subset.antisymm
              · rintro p ((hpK | hpPrefix) | hpGap)
                · exact Or.inl hpK
                · right
                  obtain ⟨t, ht, rfl⟩ := hpPrefix
                  exact ⟨t, ⟨ht.1, ht.2.trans (hg.le.trans (hab i.succ))⟩, rfl⟩
                · right
                  obtain ⟨t, ht, rfl⟩ := hpGap
                  exact ⟨t, ⟨unitInterval.nonneg t, ht.2.trans (hab i.succ)⟩, rfl⟩
              · rintro p (hpK | hpPrefix)
                · exact Or.inl (Or.inl hpK)
                · obtain ⟨t, ht, rfl⟩ := hpPrefix
                  by_cases hleft : t ≤ b i.castSucc
                  · exact Or.inl (Or.inr ⟨t, ⟨ht.1, hleft⟩, rfl⟩)
                  · by_cases hright : t ≤ a i.succ
                    · exact Or.inr ⟨t, ⟨(lt_of_not_ge hleft).le, hright⟩, rfl⟩
                    · exact Or.inl (Or.inl (hcovered i.succ
                        ⟨t, ⟨(lt_of_not_ge hright).le, ht.2⟩, rfl⟩))
            rw [heq] at hresult
            refine ⟨hresult.1, ?_⟩
            have hbound := hresult.2.trans (Nat.add_le_add_right ih.2 1)
            simpa only [Fin.val_succ, Fin.val_castSucc, Nat.add_assoc] using hbound
      let l : Fin (n + 1) := Fin.last n
      have hlast := hprefix l
      letI : Finite (ConnectedComponents (↥((P l)ᶜ))) := hlast.1
      by_cases hlast_one : b l = 1
      · have heq : P l = K ∪ Set.range γ := by
          dsimp [P]
          rw [hlast_one]
          congr 1
          apply Set.Subset.antisymm
          · exact image_subset_range _ _
          · rintro p ⟨t, rfl⟩
            exact ⟨t, ⟨unitInterval.nonneg t, unitInterval.le_one t⟩, rfl⟩
        rw [heq] at hlast
        simpa only [l, Fin.val_last, Nat.add_sub_cancel] using hlast
      · have hlast_lt : b l < 1 := lt_of_le_of_ne (unitInterval.le_one _) hlast_one
        have hsub : Injective (γ.subpath (b l) 1) :=
          (Path.injective_subpath_iff hγ _ _).mpr hlast_one
        have hinter : P l ∩ Set.range (γ.subpath (b l) 1) = {γ (b l)} := by
          rw [Path.range_subpath_of_le γ _ _ hlast_lt.le]
          apply Set.Subset.antisymm
          · rintro p ⟨hp, t, ht, rfl⟩
            have htle : t ≤ b l := by
              rcases hp with hpK | hpPrefix
              · obtain ⟨j, hj⟩ := (hcover t).mp hpK
                have hbj : b j ≤ b l := by
                  rcases (Fin.le_last j).eq_or_lt with rfl | hjlt
                  · exact le_rfl
                  · exact (hgap j l hjlt).le.trans (hab l)
                exact hj.2.trans hbj
              · obtain ⟨u, hu, hut⟩ := hpPrefix
                have hut' : u = t := hγ hut
                subst u
                exact hu.2
            have htEq : t = b l := le_antisymm htle ht.1
            simpa only [Set.mem_singleton_iff, htEq]
          · rintro p rfl
            exact ⟨Or.inl (hbK l), ⟨b l, ⟨le_rfl, unitInterval.le_one _⟩, rfl⟩⟩
        have hresult := arc_insertion_le_of_preconnected_intersection
          (P l) (hcompact l) (γ.subpath (b l) 1) hsub
          (by rw [hinter]; exact isPreconnected_singleton)
        have heq : P l ∪ Set.range (γ.subpath (b l) 1) = K ∪ Set.range γ := by
          rw [Path.range_subpath_of_le γ _ _ hlast_lt.le]
          apply Set.Subset.antisymm
          · rintro p ((hpK | hpPrefix) | hpSuffix)
            · exact Or.inl hpK
            · exact Or.inr (image_subset_range _ _ hpPrefix)
            · exact Or.inr (image_subset_range _ _ hpSuffix)
          · rintro p (hpK | ⟨t, rfl⟩)
            · exact Or.inl (Or.inl hpK)
            · by_cases ht : t ≤ b l
              · exact Or.inl (Or.inr ⟨t, ⟨unitInterval.nonneg t, ht⟩, rfl⟩)
              · exact Or.inr ⟨t, ⟨(lt_of_not_ge ht).le, unitInterval.le_one t⟩, rfl⟩
        rw [heq] at hresult
        refine ⟨hresult.1, ?_⟩
        have hbound := hresult.2.trans hlast.2
        simpa only [l, Fin.val_last, Nat.add_sub_cancel] using hbound

/-- Passing to the path parameter preserves the actual connected components
of its intersection with the old planar set. -/
def arcIntersectionHomeomorph (K : Set ℂ) {x y : ℂ}
    (γ : Path x y) (hγ : Injective γ) :
    ↥(γ ⁻¹' K) ≃ₜ ↥(K ∩ Set.range γ) where
  toFun t := ⟨γ t.val, t.property, Set.mem_range_self t.val⟩
  invFun p := ⟨(γ.rangeHomeomorph hγ).symm ⟨p.val, p.property.2⟩, by
    change γ ((γ.rangeHomeomorph hγ).symm ⟨p.val, p.property.2⟩) ∈ K
    rw [Path.apply_rangeHomeomorph_symm]
    exact p.property.1⟩
  left_inv t := by
    apply Subtype.ext
    exact Path.rangeHomeomorph_symm_apply_coe γ hγ t.val (Set.mem_range_self t.val)
  right_inv p := by
    apply Subtype.ext
    exact Path.apply_rangeHomeomorph_symm γ hγ ⟨p.val, p.property.2⟩
  continuous_toFun := (γ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((γ.rangeHomeomorph hγ).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- The unrestricted compact arc insertion bound. Actual overlap intervals
are allowed; only their connected components are counted. -/
theorem arc_insertion_le_components_sub_one (K : Set ℂ)
    [Finite (ConnectedComponents (↥(Kᶜ)))] (hK : IsCompact K)
    {x y : ℂ} (γ : Path x y) (hγ : Injective γ)
    [Finite (ConnectedComponents (↥(K ∩ Set.range γ)))] :
    Finite (ConnectedComponents (↥((K ∪ Set.range γ)ᶜ))) ∧
      Nat.card (ConnectedComponents (↥((K ∪ Set.range γ)ᶜ))) ≤
        Nat.card (ConnectedComponents (↥(Kᶜ))) +
          (Nat.card (ConnectedComponents (↥(K ∩ Set.range γ))) - 1) := by
  let e := componentsEquiv (arcIntersectionHomeomorph K γ hγ)
  letI : Finite (ConnectedComponents (↥(γ ⁻¹' K))) :=
    Finite.of_injective e e.injective
  have hcompact : IsCompact (γ ⁻¹' K) := (hK.isClosed.preimage γ.continuous).isCompact
  obtain ⟨a, b, hab, hgap, hcover⟩ := compact_unitInterval_components (γ ⁻¹' K) hcompact
  have hc : ∀ t : unitInterval, γ t ∈ K ↔ ∃ i, a i ≤ t ∧ t ≤ b i := by
    intro t
    change t ∈ γ ⁻¹' K ↔ _
    have hmem := congrArg (fun S : Set unitInterval => t ∈ S) hcover
    constructor
    · intro ht
      have hu := Eq.mp hmem ht
      simpa only [Set.mem_iUnion, Set.mem_Icc] using hu
    · intro ht
      apply Eq.mpr hmem
      simpa only [Set.mem_iUnion, Set.mem_Icc] using ht
  have hresult := arc_insertion_le_of_ordered_intervals K hK γ hγ
    (Nat.card (ConnectedComponents (↥(γ ⁻¹' K)))) a b hab hgap hc
  have hcard := Nat.card_congr e
  rwa [hcard] at hresult

end Lollipop.PlaneTopology
