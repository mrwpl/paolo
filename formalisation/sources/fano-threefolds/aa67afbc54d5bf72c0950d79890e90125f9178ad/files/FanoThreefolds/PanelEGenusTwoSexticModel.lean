import FanoThreefolds.PanelEGenusTwoSexticTarget
import FanoThreefolds.DoubleSolidConstructionBranch
import FanoThreefolds.DoubleSolidCanonical

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds.PanelE

attribute [local instance] sexticLineInvertible

set_option maxRecDepth 6000 in
/-- The quadratic multiplication cuts out precisely the ideal sheaf of the homogeneous sextic. -/
theorem sexticBranchIdealAgreement {k : Type u} [Field k]
    (F : polyGrading k 3 6) (nz : F.val ≠ 0) : SexticBranchIdealAgreement F := by
  let P := DoubleSolidBase k
  let T := doubleSolidTwist k 6
  let z := degreeSection (polyGrading k 3) 6 F
  let e := sexticSquareDualIso k
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property T :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidTwistInvertible k 6)
  apply Scheme.IdealSheafData.ext
  funext U
  rw [MMP.Mori.zeroSchemeIdeal_ideal_eq_span_range]
  have rangeEq : Set.range ((sexticPairing F).val.app (op U.1)) =
      (Set.range ((dualEvalHom T z).val.app (op U.1)) : Set Γ(P,U.1)) := by
    let ev := (_root_.SheafOfModules.evaluation P.ringCatSheaf (op U.1)).mapIso e
    change Set.range (fun x => (dualEvalHom T z).val.app (op U.1) (ev.hom x)) = _
    exact ev.toLinearEquiv.surjective.range_comp _
  exact (congrArg (fun a : Set Γ(P,U.1) => Ideal.span a) rangeEq).trans
    (doubleSolid_span_dualEval T z (degreeSection_ne_zero k 3 6 F nz) U)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.ProjectiveSpace.Cohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
universe u
namespace FanoThreefolds.PanelE
attribute [local instance] MvPolynomial.gradedAlgebra sexticLineInvertible doubleSolidTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

set_option maxRecDepth 6000 in
theorem sexticNativeAlgebra {k : Type u} [Field k] (F : polyGrading k 3 6) :
    HasSexticPushforwardAlgebra (sexticDoubleProjection F) F :=
  ⟨cyclicDoubleOddInclusion (sexticLine k) (sexticPairing F),
    cyclicDoubleEvenOdd_bijective (sexticLine k) (sexticPairing F),
    cyclicDoubleOdd_mul (sexticLine k) (sexticPairing F)⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE

/-- The triangle identifies the original polarization with the pullback of the model
polarization along the same isomorphism, and gives the induced triangle over the ground field. -/
theorem sexticIso_preserves_polarization {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (L : X.Modules) (π : X ⟶ DoubleSolidBase k)
    (complete : HasCompleteDoubleSolidMap s L π) (F : polyGrading k 3 6)
    (e : X ≅ SexticDoubleCover F) (triangle : e.hom ≫ sexticDoubleProjection F = π) :
    e.hom ≫ (sexticDoubleProjection F ≫ projToSpecCoeff k 3) = s ∧
      Nonempty ((Scheme.Modules.pullback e.hom).obj
        ((Scheme.Modules.pullback (sexticDoubleProjection F)).obj (doubleSolidTwist k 1)) ≅ L) := by
  refine ⟨(Category.assoc _ _ _).symm.trans ?_, ?_⟩
  · exact (congrArg (fun f => f ≫ projToSpecCoeff k 3) triangle).trans complete.1
  · obtain ⟨q⟩ := complete.2.1
    exact ⟨(Scheme.Modules.pullbackComp e.hom (sexticDoubleProjection F)).app (doubleSolidTwist k 1) ≪≫
      (Scheme.Modules.pullbackCongr triangle).app (doubleSolidTwist k 1) ≪≫ q⟩

end FanoThreefolds.PanelE

end
