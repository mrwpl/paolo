import RationalCurves.GenericSubbundle

/-! Both characteristic cases at the generic point of the reduced image. Test all intrinsic directions on all regular functions. -/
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

theorem direction_expanded (hc : CharZero K ∨ IsIso i) :
    letI : Algebra K T.curve.carrier.functionField := (Chart.constantsAt K T.curve.carrier).toAlgebra
    let g := (T.curve.carrier.germToFunctionField T.openCurve).hom.comp (T.curve.ι.app A.target).hom
    ∀ D : Derivation K T.curve.carrier.functionField T.curve.carrier.functionField,
      ∃ m : ℕ, ∃ v : Fin m → Γ(V,A.target), ∃ t : Fin m → T.curve.carrier.functionField,
        ∀ a : Γ(X,A.target), D (g a) = ∑ j,
          g (dualPair (i.app A.target (v j)) le_rfl (Tangent.d (overField K X) a)) * t j :=
  T.intrinsic_direction hc

#check direction_expanded
#check Chart.Parametrization.intrinsic_equations
#check Extension.descend_test
#print axioms Extension.descend_test
#print axioms Cone.Data.Chart.Parametrization.factor
#print axioms Cone.Data.Chart.Parametrization.factor_ne
#print axioms Cone.Data.Chart.Parametrization.generic_coordinates
#print axioms Cone.Data.Chart.Parametrization.intrinsic_equations
#print axioms Cone.Data.Chart.Parametrization.intrinsic_direction
#print axioms direction_expanded
end
end RationalCurves
