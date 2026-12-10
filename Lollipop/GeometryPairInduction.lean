module

public import Lollipop.GeometryPairComponents

@[expose] public section

namespace Lollipop.Geometry

open scoped BigOperators Classical

/-- Separate the pairs involving the new first lollipop from all old pairs. -/
theorem totalPairComponents_succ {n : ℕ} (A : Fin (n + 1) → Lollipop) :
    totalPairComponents A =
      (∑ i : Fin n, Nat.card (PairComponents (A 0) (A i.succ))) +
        totalPairComponents (fun i : Fin n => A i.succ) := by
  have hpos (i : Fin n) : (0 : Fin (n + 1)) < i.succ := by
    change 0 < i.val + 1
    omega
  simp only [totalPairComponents, Fin.sum_univ_succ]
  simp only [lt_self_iff_false, not_lt_zero, hpos, Fin.succ_lt_succ_iff,
    ite_false, ite_true, zero_add]

end Lollipop.Geometry
