module

public import Lollipop.GeometryFiniteness
public import TauCeti.Geometry.Manifold.Connected
public import TauCeti.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section

/-!
# Compactifying unbounded planar networks without changing their regions

Inversion about a point off a closed set sends infinity to a single new
vertex. Its complementary regions are the original regions with one
ordinary point removed. Deleting a point from an open planar component
does not disconnect it, so the region count is unchanged.
-/

namespace Lollipop.PlaneTopology

open Set Function

/-- A homeomorphism induces a genuine equivalence of component quotients. -/
noncomputable def componentsEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
    rw [e.symm_apply_apply]
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e (e.symm x)) = ConnectedComponents.mk x
    rw [e.apply_symm_apply]

def punctureInclusion (U : Set ℂ) (p : ℂ) : ↥(U \ {p}) → U :=
  fun z => ⟨z.val, z.property.1⟩

theorem continuous_punctureInclusion (U : Set ℂ) (p : ℂ) :
    Continuous (punctureInclusion U p) :=
  continuous_subtype_val.subtype_mk _

noncomputable def punctureComponentsMap (U : Set ℂ) (p : ℂ) :
    ConnectedComponents (↥(U \ {p})) → ConnectedComponents U :=
  (continuous_punctureInclusion U p).connectedComponentsMap

/-- Removing one point from a planar open set induces a bijection on its
actual connected components, including when the removed point lies outside it. -/
theorem punctureComponentsMap_bijective {U : Set ℂ} (hU : IsOpen U) (p : ℂ) :
    Bijective (punctureComponentsMap U p) := by
  have hdim : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  constructor
  · intro c d hcd
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    have hxy : x.val ∈ connectedComponentIn U y.val :=
      ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mp hcd
    have hC : IsPreconnected (connectedComponentIn U y.val \ {p}) :=
      TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
        (E := ℂ) hdim hU.connectedComponentIn isPreconnected_connectedComponentIn
        isClosed_singleton (subsingleton_singleton.isDiscrete)
    exact hC.connectedComponents_mk_eq (s := U \ {p})
      (fun z hz => ⟨connectedComponentIn_subset U y.val hz.1, hz.2⟩)
      ⟨hxy, x.property.2⟩ ⟨mem_connectedComponentIn y.property.1, y.property.2⟩
  · intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    have hCopen : IsOpen (connectedComponentIn U y.val) := hU.connectedComponentIn
    have hyC := mem_connectedComponentIn y.property
    obtain ⟨z, hzC, hzp⟩ : ∃ z ∈ connectedComponentIn U y.val, z ≠ p := by
      by_cases hyp : y.val = p
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hCopen y.val hyC
        obtain ⟨z, hz⟩ := (TauCeti.isConnected_ball_sdiff_singleton hdim y.val hr).nonempty
        exact ⟨z, hball hz.1, by simpa only [hyp, mem_singleton_iff] using hz.2⟩
      · exact ⟨y.val, hyC, hyp⟩
    have hzU : z ∈ U := connectedComponentIn_subset U y.val hzC
    refine ⟨ConnectedComponents.mk ⟨z, hzU, hzp⟩, ?_⟩
    exact ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr hzC

noncomputable def punctureComponentsEquiv {U : Set ℂ} (hU : IsOpen U) (p : ℂ) :
    ConnectedComponents (↥(U \ {p})) ≃ ConnectedComponents U :=
  Equiv.ofBijective (punctureComponentsMap U p) (punctureComponentsMap_bijective hU p)

def invertedSet (p : ℂ) (K : Set ℂ) : Set ℂ :=
  insert 0 ((fun z => (z - p)⁻¹) '' K)

/-- Complex inversion is a homeomorphism between the new complement and
the original punctured complement. No boundedness assumption is needed. -/
noncomputable def inversionComplement (p : ℂ) (K : Set ℂ) :
    ↥(Kᶜ \ {p}) ≃ₜ ↥((invertedSet p K)ᶜ) where
  toFun z := ⟨(z.val - p)⁻¹, by
    intro hz
    rcases hz with hz | ⟨w, hw, hwz⟩
    · exact sub_ne_zero.mpr z.property.2 (inv_eq_zero.mp hz)
    · have hwz' : w = z.val := sub_left_injective (inv_injective hwz)
      exact z.property.1 (hwz' ▸ hw)⟩
  invFun z := ⟨p + z.val⁻¹, by
    constructor
    · intro hzK
      apply z.property
      right
      refine ⟨p + z.val⁻¹, hzK, ?_⟩
      simp
    · intro hzp
      change p + z.val⁻¹ = p at hzp
      have hz0 : z.val = 0 := inv_eq_zero.mp (by linear_combination hzp)
      exact z.property (Or.inl hz0)⟩
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv z := by
    apply Subtype.ext
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (continuous_subtype_val.sub continuous_const).inv₀
    intro z
    exact sub_ne_zero.mpr z.property.2
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_const.add
    apply continuous_subtype_val.inv₀
    intro z hz
    exact z.property (Or.inl hz)

/-- The actual connected regions survive inversion and the added infinity
vertex. This is the topological bridge used before applying planar Euler. -/
noncomputable def inversionRegionsEquiv {K : Set ℂ} (hK : IsClosed K) (p : ℂ) :
    ConnectedComponents (↥((invertedSet p K)ᶜ)) ≃ ConnectedComponents (↥Kᶜ) :=
  (componentsEquiv (inversionComplement p K)).symm.trans
    (punctureComponentsEquiv hK.isOpen_compl p)

theorem inversion_regions_card {K : Set ℂ} (hK : IsClosed K) (p : ℂ) :
    Nat.card (ConnectedComponents (↥((invertedSet p K)ᶜ))) =
      Nat.card (ConnectedComponents (↥Kᶜ)) :=
  Nat.card_congr (inversionRegionsEquiv hK p)

end Lollipop.PlaneTopology
