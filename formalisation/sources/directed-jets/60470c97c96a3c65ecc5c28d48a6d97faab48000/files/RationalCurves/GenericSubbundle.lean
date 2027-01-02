import RationalCurves.ImageEquations
import RationalCurves.EvaluateOnTarget
import RationalCurves.TangentByForms

/-! The two cases of the last paragraph of version 13. No separability
assumption is made when the inclusion is an isomorphism. -/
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

theorem intrinsic_direction (hc : CharZero K ∨ IsIso i) :
    letI : Algebra K T.curve.carrier.functionField := (constantsAt K T.curve.carrier).toAlgebra
    ∀ (D : Derivation K T.curve.carrier.functionField T.curve.carrier.functionField),
      InFields i T.onImage D := by
  letI : Algebra K T.curve.carrier.functionField := (constantsAt K T.curve.carrier).toAlgebra
  intro D
  rcases hc with h | h
  · apply in_fields A.target_affine A.split T.onImage T.image_field D
    intro z hz
    apply A.euler_suffices T.onImage z
    intro u
    simp only [hz,T.image_field]
    exact T.intrinsic_equations D u
  · exact in_full A.target_affine A.split A.basis T.onImage T.image_field D

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
