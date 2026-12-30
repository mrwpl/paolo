import RationalCurves.CurveFromPositivity
import RationalCurves.DetectOnFractions

/-! Use the reduced image, closed in X. Lift an affine function on
that image with nonzero derivative to a function on the ambient chart. -/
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

theorem visible_direction :
    letI : Algebra K T.curve.carrier.functionField := (constantsAt K T.curve.carrier).toAlgebra
    ∃ (D : Derivation K T.curve.carrier.functionField T.curve.carrier.functionField)
      (a : Γ(X,A.target)), D (T.onImage a) ≠ 0 := by
  letI : Algebra K T.curve.carrier.functionField := (constantsAt K T.curve.carrier).toAlgebra
  obtain ⟨e,he⟩ := T.rational
  obtain ⟨D,x,hx⟩ := rational_direction (K := K) e he
  have := functionField_isFractionRing_of_isAffineOpen T.curve.carrier _ T.affine_curve
  obtain ⟨b,hb⟩ := detect Γ(T.curve.carrier,T.openCurve) D hx
  obtain ⟨a,ha⟩ := T.curve.ι.app_surjective A.target A.target_affine b
  refine ⟨D,a,?_⟩
  rw [← ha] at hb
  exact hb

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
