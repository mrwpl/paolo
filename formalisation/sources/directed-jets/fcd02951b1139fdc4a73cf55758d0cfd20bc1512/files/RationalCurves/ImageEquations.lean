import RationalCurves.ImageCoordinates
import RationalCurves.DescendParameterTest

/-! The specified homogeneous forms kill all intrinsic directions
of the image when the base field has characteristic zero. -/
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

theorem intrinsic_equations [CharZero K] :
    letI : Algebra K T.curve.carrier.functionField := (constantsAt K T.curve.carrier).toAlgebra
    ∀ (D : Derivation K T.curve.carrier.functionField T.curve.carrier.functionField)
      (u : Fin d.system.count),
      (d.system.polynomial u).value (constantsAt K T.curve.carrier)
        (T.onImage ∘ A.ratioOn) (fun j => D (T.onImage (A.ratioOn j))) = 0 := by
  letI : Algebra K T.curve.carrier.functionField := (constantsAt K T.curve.carrier).toAlgebra
  intro D u
  exact descend_test T.toRat T.toRat_field T.toRat_varies D _ T.Q (T.sol.2.2.2.2.1 u)
    (T.onImage ∘ A.ratioOn) T.factor T.factor_ne T.generic_coordinates

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
