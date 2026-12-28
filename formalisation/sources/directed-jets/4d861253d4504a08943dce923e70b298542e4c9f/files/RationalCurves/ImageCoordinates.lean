import RationalCurves.ImageDirection

/-! Use the coordinate which is nonzero at the marked point.
It remains nonzero at the generic point of the parameter line. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

open AffinePoint Extension
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)

namespace Parametrization
variable {A} (T : A.Parametrization)
variable [IsProper (overField K X)]

def factor := algebraMap (Polynomial K) (RatFunc K) (T.Q A.l)

theorem factor_ne : T.factor ≠ 0 := by
  have h : T.Q A.l ≠ 0 := by
    intro he
    have hj := T.sol.1 A.l
    rw [he,Polynomial.coeff_zero] at hj
    exact T.sol.2.1 hj.symm
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr h

theorem generic_coordinates (j : Fin (d.N+1)) :
    algebraMap (Polynomial K) (RatFunc K) (T.Q j) =
      T.factor * T.toRat (T.onImage (A.ratioOn j)) := by
  have h := congrArg (genericValue T.np) (T.fraction j)
  rw [map_mul,genericValue_apply,genericValue_apply] at h
  rw [T.generic_pull]
  exact h

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
