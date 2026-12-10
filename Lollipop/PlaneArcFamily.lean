module

public import Lollipop.PlaneArcNetwork

@[expose] public section

/-! # Finite families of actual injective planar paths -/

namespace Lollipop.PlaneTopology

open Set Function

structure ArcFamily (E : Type*) where
  source : E → ℂ
  target : E → ℂ
  arc : ∀ e, Path (source e) (target e)
  injective : ∀ e, Injective (arc e)

namespace ArcFamily

variable {E : Type*} (F : ArcFamily E)

def support : Set ℂ := ⋃ e, range (F.arc e)

end ArcFamily
end Lollipop.PlaneTopology
