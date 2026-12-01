import Negativity.CurveNormalizationProperties
import Negativity.MeromorphicSheaf
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Integral closure charts for the intrinsic normalization are normal rings. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u


/-- The generic-point scheme has the original function field as its ring of
sections over the inverse image of any nonempty open. -/
def genericSectionRingEquiv (C : Scheme.{u}) [IsIntegral C]
    (U : C.Opens) [Nonempty U] :
    Γ(Spec C.functionField, (genericToScheme C) ⁻¹ᵁ U) ≃+* C.functionField :=
  (((Spec C.functionField).presheaf.mapIso
    (eqToIso (genericToScheme_preimage_eq_top C U).symm).op) ≪≫
      Scheme.ΓSpecIso C.functionField).commRingCatIsoToRingEquiv

/-- The integral-closure ring used by Mathlib's normalization on a nonempty
affine chart is integrally closed. No separability or finite-normalization
assumption is needed. -/
theorem normalizationDiagram_isIntegrallyClosed
    (C : Scheme.{u}) [IsIntegral C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed
      ((genericToScheme C).normalizationDiagram.obj (.op U)) := by
  let S := Γ(Spec C.functionField, (genericToScheme C) ⁻¹ᵁ U)
  let e : S ≃+* C.functionField := genericSectionRingEquiv C U
  letI : Field S :=
    (e.isField (Field.toIsField C.functionField)).toField
  letI : Algebra Γ(C, U) S := ((genericToScheme C).app U).hom.toAlgebra
  let eA : S ≃ₐ[Γ(C, U)] C.functionField :=
    { e with commutes' := fun r => genericApp_value C U r }
  letI : IsFractionRing Γ(C, U) C.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen C U hU
  letI : IsFractionRing Γ(C, U) S := IsFractionRing.of_algEquiv eA.symm
  change IsIntegrallyClosed (integralClosure Γ(C, U) S)
  exact integralClosure.isIntegrallyClosedOfFiniteExtension S

/-- Each nonempty affine normalization chart is an integral domain. -/
theorem normalizationDiagram_isDomain
    (C : Scheme.{u}) [IsIntegral C]
    (U : C.Opens) (_hU : IsAffineOpen U) [Nonempty U] :
    IsDomain ((genericToScheme C).normalizationDiagram.obj (.op U)) := by
  let S := Γ(Spec C.functionField, (genericToScheme C) ⁻¹ᵁ U)
  let e : S ≃+* C.functionField := genericSectionRingEquiv C U
  letI : Field S := (e.isField (Field.toIsField C.functionField)).toField
  letI : Algebra Γ(C, U) S := ((genericToScheme C).app U).hom.toAlgebra
  change IsDomain (integralClosure Γ(C, U) S)
  infer_instance

end Negativity
