import Negativity.NormalCurveDVR

/-! A section vanishes at a geometric point exactly when its germ is a
nonunit in the local ring. -/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Negativity

universe u

theorem mem_affinePointPrime_iff_not_isUnit_germ
    (X : Scheme.{u}) (U : X.Opens) (hU : IsAffineOpen U)
    (x : U) (a : Γ(X, U)) :
    a ∈ (hU.primeIdealOf x).asIdeal ↔
      ¬ IsUnit (X.presheaf.germ U x x.2 a) := by
  rw [hU.primeIdealOf_eq_map_closedPoint x]
  change a ∈ (maximalIdeal (X.presheaf.stalk x)).comap
      (X.presheaf.germ U x x.2).hom ↔ _
  simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]

end Negativity
