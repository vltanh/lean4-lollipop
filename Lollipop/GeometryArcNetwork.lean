module

public import Lollipop.GeometryArcFamily
public import Lollipop.GeometryArcIntersections
public import Lollipop.PlaneArcCounting

@[expose] public section

noncomputable section

/-!
# The finite connected network of a lollipop arrangement

Actual finite carrier intersections suffice. Crossings need not be transverse,
and no restriction on the number of carriers through one point is imposed.
-/

namespace Lollipop.Geometry

open Set Function Lollipop.PlaneTopology
open scoped Classical unitInterval

theorem finite_insert_image_inter {X Y : Type*} (f : X → Y) (hf : Injective f)
    (a : Y) {S T : Set X} (h : (S ∩ T).Finite) :
    (insert a (f '' S) ∩ insert a (f '' T)).Finite := by
  apply ((h.image f).insert a).subset
  rintro z ⟨hz, hw⟩
  rcases hz with hz | ⟨x, hx, hxz⟩
  · exact Or.inl hz
  · rcases hw with hw | ⟨y, hy, hyz⟩
    · exact Or.inl hw
    · have hxy : x = y := hf (hxz.trans hyz.symm)
      subst y
      exact Or.inr ⟨x, ⟨hx, hy⟩, hxz⟩

theorem finite_semicircle_stem_inter (A : Lollipop) (sign : ℝ) (hsign : sign ^ 2 = 1) :
    (range (semicirclePoint A sign) ∩ stem A).Finite := by
  apply (rayCircle_finite A A).subset
  rintro z ⟨⟨t, rfl⟩, hz⟩
  exact ⟨hz, semicirclePoint_mem_circle A hsign t⟩

theorem arcFamilyPath_range_subset {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (hp : p ∉ complexArrangement A) (k : Fin n × Fin 3) :
    range (arcFamilyPath A p hp k) ⊆ insert 0 (invertPoint p '' carrier (A k.1)) := by
  intro z hz
  rw [← three_arc_ranges A p hp k.1]
  rcases k with ⟨i, j⟩
  fin_cases j
  · exact Or.inl (Or.inl hz)
  · exact Or.inl (Or.inr hz)
  · exact Or.inr hz

theorem arcFamilyPath_circle_ray_finite {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (hp : p ∉ complexArrangement A) (i : Fin n) (j : Fin 3) (hj : j ≠ 2) :
    (range (arcFamilyPath A p hp (i, j)) ∩
      range (arcFamilyPath A p hp (i, 2))).Finite := by
  fin_cases j
  · change (range (arcFamilyPath A p hp (i, 0)) ∩
      range (arcFamilyPath A p hp (i, 2))).Finite
    rw [arcFamilyPath_range_zero A p hp i, arcFamilyPath_range_two A p hp i]
    exact (finite_insert_image_inter (invertPoint p) (invertPoint_injective p) 0
      (finite_semicircle_stem_inter (A i) 1 (by norm_num))).subset
      (fun z hz => ⟨Or.inr hz.1, hz.2⟩)
  · change (range (arcFamilyPath A p hp (i, 1)) ∩
      range (arcFamilyPath A p hp (i, 2))).Finite
    rw [arcFamilyPath_range_one A p hp i, arcFamilyPath_range_two A p hp i]
    exact (finite_insert_image_inter (invertPoint p) (invertPoint_injective p) 0
      (finite_semicircle_stem_inter (A i) (-1) (by norm_num))).subset
      (fun z hz => ⟨Or.inr hz.1, hz.2⟩)
  · exact (hj rfl).elim

/-- Distinct initial arcs have finite intersections whenever distinct actual
lollipop carriers do. -/
theorem compactifiedArcFamily_finite_intersections {n : ℕ}
    (A : Fin n → Lollipop) (p : ℂ) (hp : p ∉ complexArrangement A)
    (hfinite : Pairwise fun i j => (carrier (A i) ∩ carrier (A j)).Finite) :
    Pairwise fun e f =>
      (range ((compactifiedArcFamily A p hp).arc e) ∩
        range ((compactifiedArcFamily A p hp).arc f)).Finite := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hne
  by_cases hij : i = j
  · subst j
    change (range (arcFamilyPath A p hp (i, a)) ∩
      range (arcFamilyPath A p hp (i, b))).Finite
    fin_cases a <;> fin_cases b
    · exact (hne rfl).elim
    · change (range (arcFamilyPath A p hp (i, 0)) ∩
        range (arcFamilyPath A p hp (i, 1))).Finite
      rw [arcFamilyPath_range_zero A p hp i, arcFamilyPath_range_one A p hp i,
        ← Set.image_inter (invertPoint_injective p)]
      exact (semicircle_ranges_inter_finite (A i)).image _
    · exact arcFamilyPath_circle_ray_finite A p hp i 0 (by decide)
    · rw [Set.inter_comm]
      change (range (arcFamilyPath A p hp (i, 0)) ∩
        range (arcFamilyPath A p hp (i, 1))).Finite
      rw [arcFamilyPath_range_zero A p hp i, arcFamilyPath_range_one A p hp i,
        ← Set.image_inter (invertPoint_injective p)]
      exact (semicircle_ranges_inter_finite (A i)).image _
    · exact (hne rfl).elim
    · exact arcFamilyPath_circle_ray_finite A p hp i 1 (by decide)
    · rw [Set.inter_comm]
      exact arcFamilyPath_circle_ray_finite A p hp i 0 (by decide)
    · rw [Set.inter_comm]
      exact arcFamilyPath_circle_ray_finite A p hp i 1 (by decide)
    · exact (hne rfl).elim
  · apply (finite_insert_image_inter (invertPoint p) (invertPoint_injective p) 0
      (hfinite hij)).subset
    exact Set.inter_subset_inter
      (arcFamilyPath_range_subset A p hp (i, a))
      (arcFamilyPath_range_subset A p hp (j, b))

noncomputable def compactifiedCuts {n : ℕ}
    (A : Fin n → Lollipop) (p : ℂ) (hp : p ∉ complexArrangement A)
    (hfinite : Pairwise fun i j => (carrier (A i) ∩ carrier (A j)).Finite) :
    (compactifiedArcFamily A p hp).Cuts :=
  (compactifiedArcFamily A p hp).cutsOfFiniteIntersections
    (compactifiedArcFamily_finite_intersections A p hp hfinite)

/-- Subdividing the actual paths leaves a connected graph because each
circle is attached to its ray, and every ray reaches the common infinity vertex. -/
theorem compactifiedCuts_connected {n : ℕ} (hn : 0 < n)
    (A : Fin n → Lollipop) (p : ℂ) (hp : p ∉ complexArrangement A)
    (C : (compactifiedArcFamily A p hp).Cuts) : C.network.graph.Connected := by
  let i₀ : Fin n := ⟨0, hn⟩
  let o : C.Vertex := C.vertex (i₀, 2) 0
  have ho : o.val = 0 := by
    rw [C.vertex_first_val]
    rfl
  have hray (i : Fin n) : C.vertex (i, 2) 0 = o := by
    apply Subtype.ext
    rw [C.vertex_first_val, ho]
    rfl
  have hanchor (i : Fin n) (j : Fin 3) (hj : j ≠ 2) :
      C.vertex (i, j) 0 = C.vertex (i, 2) (Fin.last (C.size (i, 2))) := by
    apply Subtype.ext
    rw [C.vertex_first_val, C.vertex_last_val]
    change (if j = 2 then 0 else _) = _
    rw [ite_eq_right hj]
    rfl
  have hreach (v : C.Vertex) : C.network.graph.Reachable o v := by
    obtain ⟨⟨⟨i, j⟩, k⟩, hk⟩ := v.property
    have hv : C.vertex (i, j) k = v := Subtype.ext hk
    rw [← hv]
    by_cases hj : j = 2
    · subst j
      rw [← hray i]
      exact C.reachable_on_arc (i, 2) 0 k
    · have h₁ := C.reachable_on_arc (i, 2) 0 (Fin.last (C.size (i, 2)))
      have h₂ := C.reachable_on_arc (i, j) 0 k
      rw [hray i, ← hanchor i j hj] at h₁
      exact h₁.trans h₂
  exact @SimpleGraph.Connected.mk _ C.network.graph
    (fun a b => (hreach a).symm.trans (hreach b)) ⟨o⟩

end Lollipop.Geometry
