import Negativity.ConnectedFibersIdempotentIndicator

/-!
The characteristic idempotent is genuinely neither zero nor one when both
pieces of its clopen partition contain a point.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem disjointOpenIndicator_ne_zero
    (X : Scheme.{u}) (U V : X.Opens)
    (hdisj : U ⊓ V = ⊥) (hcover : U ⊔ V = ⊤)
    [Nonempty U] :
    disjointOpenIndicator X U V hdisj hcover ≠ 0 := by
  intro hzero
  have h := disjointOpenIndicator_restrict_left X U V hdisj hcover
  rw [hzero, map_zero] at h
  exact one_ne_zero h.symm

theorem disjointOpenIndicator_ne_one
    (X : Scheme.{u}) (U V : X.Opens)
    (hdisj : U ⊓ V = ⊥) (hcover : U ⊔ V = ⊤)
    [Nonempty V] :
    disjointOpenIndicator X U V hdisj hcover ≠ 1 := by
  intro hone
  have h := disjointOpenIndicator_restrict_right X U V hdisj hcover
  rw [hone, map_one] at h
  exact one_ne_zero h

end Negativity
