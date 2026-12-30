import RationalCurves.ImageDirection

/-! The tangent direction is intrinsic to the image, even for an inseparable parametrization. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone Cone.Data Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}


variable {A : d.Chart n r} (T : A.Parametrization) [IsProper (overField K X)]

theorem visible_expanded :
    letI : Algebra K T.curve.carrier.functionField :=
      (Chart.constantsAt K T.curve.carrier).toAlgebra
    ∃ (D : Derivation K T.curve.carrier.functionField T.curve.carrier.functionField)
      (a : Γ(X,A.target)),
      D (T.curve.carrier.germToFunctionField T.openCurve (T.curve.ι.app A.target a)) ≠ 0 :=
  T.visible_direction

#check visible_expanded
#check Extension.rational_direction
#check Extension.detect
#print axioms Extension.transport
#print axioms Extension.rational_direction
#print axioms Extension.detect
#print axioms Cone.Data.Chart.Parametrization.visible_direction
#print axioms visible_expanded
end
end RationalCurves
