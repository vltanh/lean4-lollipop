module

public import Lollipop.PlaneArcCutConstruction

@[expose] public section

noncomputable section

/-!
# Counting the pieces created by cuts

Every original arc contributes one piece plus one additional piece per
interior cut. These cardinal identities combine with the actual planar Euler
theorem and keep the geometric incidence obligations explicit.
-/

namespace Lollipop.PlaneTopology

open Set Function
open scoped BigOperators Classical unitInterval

/-- Fiber counting for a finite map whose fibers all have two elements. -/
theorem card_eq_two_mul_of_fibers {α β : Type*} [Finite α] [Fintype β]
    (f : α → β) (hf : ∀ b, Nat.card {a : α // f a = b} = 2) :
    Nat.card α = 2 * Fintype.card β := by
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma] at h
  simp_rw [hf] at h
  simpa [mul_comm] using h.symm

namespace ArcFamily.Cuts

variable {E : Type*} {F : ArcFamily E} (C : F.Cuts)

/-- A cut parameter over a vertex is the same datum as an original arc
containing that vertex. Injectivity makes the parameter unique. -/
noncomputable def cutFiberEquiv (v : C.Vertex) :
    {k : C.CutIndex // C.cutPoint k = v.val} ≃
      {e : E // v.val ∈ range (F.arc e)} := by
  let f : {k : C.CutIndex // C.cutPoint k = v.val} →
      {e : E // v.val ∈ range (F.arc e)} := fun k =>
    ⟨k.val.1, C.parameter k.val.1 k.val.2, k.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨⟨e, i⟩, hi⟩ ⟨⟨g, j⟩, hj⟩ h
    have heg : e = g := congrArg Subtype.val h
    subst g
    apply Subtype.ext
    apply Sigma.ext rfl
    apply heq_of_eq
    apply (C.parameter e).injective
    apply F.injective e
    exact hi.trans hj.symm
  · rintro ⟨e, u, hu⟩
    obtain ⟨i, hi⟩ := C.parameter_of_vertex e u (hu.symm ▸ v.property)
    refine ⟨⟨⟨e, i⟩, ?_⟩, Subtype.ext rfl⟩
    change F.arc e (C.parameter e i) = v.val
    rw [hi]
    exact hu

theorem cut_incidence_count [Fintype E] :
    (∑ e, (C.size e + 1)) =
      ∑ v : C.Vertex, Nat.card {e : E // v.val ∈ range (F.arc e)} := by
  let q : C.CutIndex → C.Vertex := fun k => C.vertex k.1 k.2
  have hindex : Nat.card C.CutIndex = ∑ e, (C.size e + 1) := by
    simp only [CutIndex, Nat.card_sigma, Nat.card_fin]
  rw [← hindex]
  calc
    Nat.card C.CutIndex = Nat.card (Σ v : C.Vertex, {k : C.CutIndex // q k = v}) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv q)).symm
    _ = ∑ v : C.Vertex, Nat.card {e : E // v.val ∈ range (F.arc e)} := by
      rw [Nat.card_sigma]
      apply Finset.sum_congr rfl
      intro v _
      let eqv : {k : C.CutIndex // q k = v} ≃
          {k : C.CutIndex // C.cutPoint k = v.val} :=
        Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
      exact Nat.card_congr (eqv.trans (C.cutFiberEquiv v))

/-- Euler in terms of the multiplicity of the original geometric arcs at
each actual cut vertex. This form also handles tangencies and many-fold hits. -/
theorem euler_incidence [Fintype E] (h : C.network.graph.Connected) :
    C.vertexSet.ncard + Nat.card (ConnectedComponents (↥F.supportᶜ)) + Fintype.card E =
      (∑ v : C.Vertex, Nat.card {e : E // v.val ∈ range (F.arc e)}) + 2 := by
  have he := C.euler_connected h
  have hi := C.cut_incidence_count
  rw [Finset.sum_add_distrib] at hi
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hi
  omega

/-- Interior cut indices omit the first and last parameter on each arc. -/
abbrev InteriorIndex := Σ e, Fin (C.size e - 1)

def interiorParameterIndex (e : E) (i : Fin (C.size e - 1)) : Fin (C.size e + 1) :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

def interiorPoint (k : C.InteriorIndex) : ℂ :=
  F.arc k.1 (C.parameter k.1 (C.interiorParameterIndex k.1 k.2))

theorem interiorParameter_pos (k : C.InteriorIndex) :
    (0 : unitInterval) < C.parameter k.1 (C.interiorParameterIndex k.1 k.2) := by
  rw [← C.first k.1]
  apply (C.parameter k.1).strictMono
  change 0 < k.2.val + 1
  omega

theorem interiorParameter_lt_one (k : C.InteriorIndex) :
    C.parameter k.1 (C.interiorParameterIndex k.1 k.2) < (1 : unitInterval) := by
  rw [← C.last k.1]
  apply (C.parameter k.1).strictMono
  change k.2.val + 1 < C.size k.1
  have := k.2.isLt
  omega

theorem pieces_eq_arcs_add_interior [Fintype E] :
    (∑ e, C.size e) = Fintype.card E + Nat.card C.InteriorIndex := by
  have hi : Nat.card C.InteriorIndex = ∑ e, (C.size e - 1) := by
    simp only [InteriorIndex, Nat.card_sigma, Nat.card_fin]
  rw [hi]
  calc
    (∑ e, C.size e) = ∑ e, (1 + (C.size e - 1)) := by
      apply Finset.sum_congr rfl
      intro e _
      have := C.size_pos e
      omega
    _ = Fintype.card E + ∑ e, (C.size e - 1) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_one]

/-- Interior cuts can be counted by their actual intersection point. -/
theorem interior_card_eq_two_mul [Fintype E] (X : Set ℂ) [Fintype X]
    (hX : ∀ k, C.interiorPoint k ∈ X)
    (htwo : ∀ x : X,
      Nat.card {k : C.InteriorIndex // C.interiorPoint k = x.val} = 2) :
    Nat.card C.InteriorIndex = 2 * Fintype.card X := by
  let f : C.InteriorIndex → X := fun k => ⟨C.interiorPoint k, hX k⟩
  apply card_eq_two_mul_of_fibers f
  intro x
  have he : {k : C.InteriorIndex // f k = x} ≃
      {k : C.InteriorIndex // C.interiorPoint k = x.val} :=
    Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
  exact (Nat.card_congr he).trans (htwo x)

/-- A disjoint base-vertex/crossing partition gives the actual vertex count. -/
theorem vertex_card_of_partition (B X : Set ℂ) (hB : B.Finite) (hX : X.Finite)
    (hd : Disjoint B X) (hcover : C.vertexSet = B ∪ X) :
    C.vertexSet.ncard = B.ncard + X.ncard := by
  rw [hcover]
  exact Set.ncard_union_eq hd hB hX

/-- The compactified lollipop count. The hypotheses are explicit arc and
point incidence counts, not a hypothesis about complementary regions. -/
theorem lollipop_region_count [Fintype E] (n c : ℕ)
    (hconn : C.network.graph.Connected)
    (harcs : Fintype.card E = 3 * n)
    (hinterior : Nat.card C.InteriorIndex = 2 * c)
    (hvertices : C.vertexSet.ncard = 2 * n + 1 + c) :
    Nat.card (ConnectedComponents (↥F.supportᶜ)) = c + n + 1 := by
  have he := C.euler_connected hconn
  have hp := C.pieces_eq_arcs_add_interior
  rw [harcs, hinterior] at hp
  rw [hvertices, hp] at he
  omega

end ArcFamily.Cuts
end Lollipop.PlaneTopology
