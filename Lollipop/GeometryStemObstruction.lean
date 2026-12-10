module

public import Lollipop.GeometryStatement

@[expose] public section

/-!
# Four stem directions cannot be pairwise obtuse

Three directions having negative scalar product with a fourth lie in the
same open half-plane. Mathlib's positive-definite bilinear-form lemma then
makes those three directions linearly independent, which is impossible in
the real plane. No angle coordinates or sorting of directions are needed.
-/

namespace Lollipop.Geometry

noncomputable def planeInner : LinearMap.BilinForm ℝ Point where
  toFun p :=
    { toFun := fun q => p.1 * q.1 + p.2 * q.2
      map_add' := by
        intro x y
        change p.1 * (x.1 + y.1) + p.2 * (x.2 + y.2) =
          (p.1 * x.1 + p.2 * x.2) + (p.1 * y.1 + p.2 * y.2)
        ring
      map_smul' := by
        intro c x
        change p.1 * (c * x.1) + p.2 * (c * x.2) =
          c * (p.1 * x.1 + p.2 * x.2)
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change (x.1 + y.1) * z.1 + (x.2 + y.2) * z.2 =
      (x.1 * z.1 + x.2 * z.2) + (y.1 * z.1 + y.2 * z.2)
    ring
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    change (c * x.1) * z.1 + (c * x.2) * z.2 =
      c * (x.1 * z.1 + x.2 * z.2)
    ring

@[simp] theorem planeInner_apply (p q : Point) :
    planeInner p q = p.1 * q.1 + p.2 * q.2 := rfl

theorem planeInner_posDef : planeInner.toQuadraticMap.PosDef := by
  intro p hp
  change 0 < p.1 * p.1 + p.2 * p.2
  by_contra h
  have hx : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hy : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  apply hp
  exact Prod.ext hx hy

/-- Among four plane vectors, a pair has nonnegative scalar product. -/
theorem no_four_pairwise_negative (v : Fin 4 → Point)
    (h : ∀ i j, i ≠ j → planeInner (v i) (v j) < 0) : False := by
  let f : Module.Dual ℝ Point := -planeInner (v 0)
  let w : Fin 3 → Point := fun i => v i.succ
  have hp (i : Fin 3) : 0 < f (w i) := by
    change 0 < -planeInner (v 0) (v i.succ)
    have hi : (0 : Fin 4) ≠ i.succ := by
      intro heq
      have hval := congrArg Fin.val heq
      change 0 = i.val + 1 at hval
      omega
    linarith [h 0 i.succ hi]
  have hn : Pairwise fun i j : Fin 3 => planeInner (w i) (w j) ≤ 0 := by
    intro i j hij
    apply le_of_lt (h i.succ j.succ _)
    intro heq
    exact hij (Fin.succ_injective 3 heq)
  have hlin := planeInner.linearIndependent_of_pairwise_le_zero
    planeInner_posDef f w hp hn
  have hcard := hlin.fintype_card_le_finrank
  norm_num [Point] at hcard

/-- The non-close-stem graph, using the scalar-product criterion for
angles strictly greater than a right angle. -/
noncomputable def stemGraph {V : Type*} (A : V → Lollipop) : SimpleGraph V where
  Adj i j := planeInner (A i).direction (A j).direction < 0
  symm := ⟨by
    intro i j h
    simpa only [planeInner_apply, mul_comm] using h⟩
  loopless := ⟨by
    intro i h
    change (A i).direction.1 * (A i).direction.1 +
      (A i).direction.2 * (A i).direction.2 < 0 at h
    nlinarith [(A i).direction_unit]⟩

/-- The actual obstruction graph of any family of radial stems is K4-free. -/
theorem stemGraph_cliqueFree {V : Type*} (A : V → Lollipop) :
    (stemGraph A).CliqueFree 4 := by
  classical
  intro s hs
  have hcard : Fintype.card s = 4 := by simpa using hs.card_eq
  let e : Fin 4 ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  apply no_four_pairwise_negative (fun i => (A (e i)).direction)
  intro i j hij
  have hne : (e i : V) ≠ (e j : V) := by
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  exact hs.isClique (e i).property (e j).property hne

end Lollipop.Geometry
