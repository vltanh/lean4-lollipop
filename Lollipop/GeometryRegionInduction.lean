module

public import Lollipop.GeometryCompactifiedSets
public import Lollipop.GeometryPairInduction
public import Lollipop.GeometryArcIntersectionFiniteness

@[expose] public section

noncomputable section

/-!
# From one geometric insertion to the unrestricted all-size bound

This induction keeps the actual pair-intersection component sum. The
topological insertion theorem is supplied separately; no perturbation or
general-position reduction occurs in the induction.
-/

namespace Lollipop.Geometry

open Set Lollipop.PlaneTopology
open scoped BigOperators Classical

theorem arrangement_succ {n : ℕ} (A : Fin (n + 1) → Lollipop) :
    arrangement A = carrier (A 0) ∪ arrangement (fun i : Fin n => A i.succ) := by
  ext q
  simp only [arrangement, mem_iUnion, mem_union, Fin.exists_fin_succ]

/-- The global counting induction, isolated from the local planar gluing
argument so its exact use of the pair allowance is explicit. -/
theorem actual_regions_le_totalPairComponents_of_insertion
    (hInsert : ∀ (K : Set ℂ), IsCompact K → IsConnected K → 0 ∈ K →
      ∀ (X : Lollipop) (p : ℂ) (hp : p ∉ complexCarrier X),
      Finite (ConnectedComponents (↥(Kᶜ))) →
      Finite (ConnectedComponents (↥(K ∩ compactifiedPointSet p (carrier X)))) →
      Finite (ConnectedComponents (↥(K ∩ range (invertedRayPath X p hp)))) →
      Finite (ConnectedComponents (↥(K ∩ range
        (invertedSemicirclePath X p hp 1 (by norm_num))))) →
      Finite (ConnectedComponents (↥(K ∩ range
        (invertedSemicirclePath X p hp (-1) (by norm_num))))) →
      Nat.card (ConnectedComponents (↥((K ∪ compactifiedPointSet p (carrier X))ᶜ))) ≤
        Nat.card (ConnectedComponents (↥(Kᶜ))) +
          Nat.card (ConnectedComponents (↥(K ∩ compactifiedPointSet p (carrier X)))))
    {n : ℕ} (A : Fin n → Lollipop) :
    Nat.card (Regions A) ≤ n + 1 + totalPairComponents A := by
  induction n with
  | zero => simp only [actual_regions_zero, totalPairComponents, Finset.univ_eq_empty,
      Finset.sum_empty, zero_add, add_zero, le_refl]
  | succ n ih =>
    let B : Fin n → Lollipop := fun i => A i.succ
    let X : Lollipop := A 0
    obtain ⟨p, hp⟩ := exists_point_notMem_complexArrangement A
    have hsplit : arrangement A = carrier X ∪ arrangement B := arrangement_succ A
    have hpX : p ∉ complexCarrier X :=
      notMem_complexCarrier_of_notMem_arrangement A p hp 0
    have hpB : p ∉ complexArrangement B := by
      rintro ⟨q, hq, hqp⟩
      apply hp
      refine ⟨q, ?_, hqp⟩
      rw [hsplit]
      exact Or.inr hq
    let K := compactifiedPointSet p (arrangement B)
    have hK : IsCompact K := isCompact_compactified_arrangement B p hpB
    have hKc : IsConnected K := isConnected_compactified_arrangement B p hpB
    have h0K : (0 : ℂ) ∈ K := Or.inl rfl
    have hKfinite : Finite (ConnectedComponents (↥(Kᶜ))) :=
      finite_compactified_arrangement_regions B p
    have hpieces := compactified_insertion_components_le B X p hpX
    rw [inter_comm (compactifiedPointSet p (carrier X))] at hpieces
    have hnew := hInsert K hK hKc h0K X p hpX hKfinite hpieces.1
      (inverted_ray_arrangement_components_finite B X p hpX)
      (inverted_semicircle_arrangement_components_finite B X p hpX 1 (by norm_num))
      (inverted_semicircle_arrangement_components_finite B X p hpX (-1) (by norm_num))
    have hunion : K ∪ compactifiedPointSet p (carrier X) =
        compactifiedPointSet p (arrangement A) := by
      rw [hsplit, compactifiedPointSet_union, union_comm]
    rw [hunion, compactified_arrangement_region_card A p] at hnew
    change Nat.card (Regions A) ≤
      Nat.card (ConnectedComponents (↥((compactifiedPointSet p (arrangement B))ᶜ))) + _ at hnew
    rw [compactified_arrangement_region_card B p] at hnew
    dsimp only [K] at hnew
    have hold := ih B
    have hpairs := totalPairComponents_succ A
    change totalPairComponents A =
      (∑ i : Fin n, Nat.card (PairComponents X (B i))) + totalPairComponents B at hpairs
    have hpieceBound := hpieces.2
    omega

end Lollipop.Geometry
