import RationalCurves.ImageFieldMap
import RationalCurves.LurothInclusion

/-! Rationality is a statement about the field of the integral
image, with constants induced from the original structure morphism. -/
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


def IsRational (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    (Γ' : IntegralCurve K X) : Prop :=
  ∃ e : Γ'.carrier.functionField ≃+* RatFunc K,
    ∀ a : K, e (constantsAt K Γ'.carrier a) = algebraMap K (RatFunc K) a

namespace Parametrization
variable {A} (T : A.Parametrization) [IsProper (overField K X)]

theorem rational : IsRational K T.curve :=
  luroth _ T.toRat T.toRat_field T.toRat_varies

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
