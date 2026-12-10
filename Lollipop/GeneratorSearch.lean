module

public import Mathlib.Data.Nat.Init

@[expose] public section

namespace Lollipop.Generator

/-- The denominator loop returns a denominator at which both guards hold.
A failed crossing guard doubles the denominator. A failed clearance guard
increments it after the crossing guard succeeds. -/
inductive Search (cross clear : ℕ → Prop) : ℕ → ℕ → Prop
  | found {k : ℕ} (hcross : cross k) (hclear : clear k) : Search cross clear k k
  | double {k l : ℕ} (hcross : ¬cross k) (next : Search cross clear (2 * k) l) :
      Search cross clear k l
  | skip {k l : ℕ} (hcross : cross k) (hclear : ¬clear k)
      (next : Search cross clear (k + 1) l) : Search cross clear k l

theorem Search.result {cross clear : ℕ → Prop} {k l : ℕ} (h : Search cross clear k l) :
    k ≤ l ∧ cross l ∧ clear l := by
  induction h with
  | found hc hf => exact ⟨Nat.le_refl _, hc, hf⟩
  | double _ _ ih => exact ⟨by omega, ih.2⟩
  | skip _ _ _ ih => exact ⟨by omega, ih.2⟩

/-- A positive starting denominator reaches a solution when both guards
hold on a tail of the natural numbers. -/
theorem Search.terminates {cross clear : ℕ → Prop} {k bound : ℕ}
    (hk : 0 < k) (hbound : ∀ d, bound ≤ d → cross d ∧ clear d) :
    ∃ l, Search cross clear k l := by
  classical
  have aux (remaining : ℕ) :
      ∀ k, 0 < k → bound - k = remaining → ∃ l, Search cross clear k l := by
    induction remaining using Nat.strongRecOn with
    | ind remaining ih =>
      intro k hpos hremaining
      by_cases hc : cross k
      · by_cases hf : clear k
        · exact ⟨k, .found hc hf⟩
        · have hlt : k < bound := Nat.lt_of_not_ge fun h => hf (hbound k h).2
          obtain ⟨l, hl⟩ := ih (bound - (k + 1)) (by omega) (k + 1) (by omega) rfl
          exact ⟨l, .skip hc hf hl⟩
      · have hlt : k < bound := Nat.lt_of_not_ge fun h => hc (hbound k h).1
        obtain ⟨l, hl⟩ := ih (bound - 2 * k) (by omega) (2 * k) (by omega) rfl
        exact ⟨l, .double hc hl⟩
  exact aux (bound - k) k hk rfl

theorem Search.unique {cross clear : ℕ → Prop} {k l m : ℕ}
    (h : Search cross clear k l) (h' : Search cross clear k m) : l = m := by
  induction h generalizing m with
  | found hc hf =>
    cases h' with
    | found => rfl
    | double hn _ => exact False.elim (hn hc)
    | skip _ hn _ => exact False.elim (hn hf)
  | double hn _ ih =>
    cases h' with
    | found hc _ => exact False.elim (hn hc)
    | double _ ht => exact ih ht
    | skip hc _ _ => exact False.elim (hn hc)
  | skip hc hn _ ih =>
    cases h' with
    | found _ hf => exact False.elim (hn hf)
    | double hn' _ => exact False.elim (hn' hc)
    | skip _ _ ht => exact ih ht

theorem Search.transport {cross clear cross' clear' : ℕ → Prop} {k l : ℕ}
    (r : Search cross clear k l)
    (h : ∀ j, k ≤ j → (cross j ↔ cross' j) ∧ (clear j ↔ clear' j)) :
    Search cross' clear' k l := by
  induction r with
  | @found k hc hf => exact .found ((h k (Nat.le_refl k)).1.mp hc) ((h k (Nat.le_refl k)).2.mp hf)
  | @double k _ hn _ ih =>
    exact .double (fun hc => hn ((h k (Nat.le_refl k)).1.mpr hc)) (ih fun j hj => h j (by omega))
  | @skip k _ hc hn _ ih =>
    exact .skip ((h k (Nat.le_refl k)).1.mp hc) (fun hf => hn ((h k (Nat.le_refl k)).2.mpr hf))
      (ih fun j hj => h j (by omega))

end Lollipop.Generator
