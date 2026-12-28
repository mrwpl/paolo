import RationalCurves.ParameterDomain
import RationalCurves.RationalLocalization

/-! Pull rational functions on the actual curve into K(t), keeping
track of restriction from the X chart. -/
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

def reader := (genericValue T.np).comp T.readCurve

theorem faithful_reader : Function.Injective T.reader :=
  (genericValue_inj T.np).comp T.faithful

def toRat : T.curve.carrier.functionField →+* RatFunc K := by
  have := functionField_isFractionRing_of_isAffineOpen T.curve.carrier _ T.affine_curve
  exact IsFractionRing.lift T.faithful_reader

theorem toRat_apply (s : Γ(T.curve.carrier,T.openCurve)) :
    T.toRat (algebraMap Γ(T.curve.carrier,T.openCurve) T.curve.carrier.functionField s) =
      genericValue T.np (T.readCurve s) := by
  have := functionField_isFractionRing_of_isAffineOpen T.curve.carrier _ T.affine_curve
  exact IsFractionRing.lift_algebraMap T.faithful_reader s

def onImage : Γ(X,A.target) →+* T.curve.carrier.functionField :=
  (T.curve.carrier.germToFunctionField T.openCurve).hom.comp (T.curve.ι.app A.target).hom

theorem generic_pull (s : Γ(X,A.target)) :
    T.toRat (T.onImage s) = genericValue T.np (T.pull s) := by
  rw [← T.reads]
  exact T.toRat_apply _

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
