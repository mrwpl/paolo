import Negativity.NormalizationFiniteLocalBranchFiberFlat
import Negativity.NormalizationFiniteSectionCompatibility

/-! The actual affine section ring of intrinsic normalization is the integral
closure of the affine curve chart inside the actual function field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

def normalizationChartIntegralClosureEquiv
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    let A := Γ(C, U)
    let V := (normalizeMap C) ⁻¹ᵁ U
    letI : Algebra A Γ(normalizeScheme C, V) :=
      ((normalizeMap C).app U).hom.toAlgebra
    Γ(normalizeScheme C, V) ≃ₐ[A]
      integralClosure A C.functionField := by
  let f := genericToScheme C
  let N := f.normalization
  let V := f.fromNormalization ⁻¹ᵁ U
  let A := Γ(C, U)
  let S := Γ(Spec C.functionField, f ⁻¹ᵁ U)
  let eS : S ≃+* C.functionField := genericSectionRingEquiv C U
  letI : Algebra A S := (f.app U).hom.toAlgebra
  let eA : S ≃ₐ[A] C.functionField :=
    { eS with commutes' := fun r => genericApp_value C U r }
  letI : Algebra A Γ(N, V) := (f.fromNormalization.app U).hom.toAlgebra
  let eB : Γ(N, V) ≃+* integralClosure A S :=
    (f.normalizationObjIso hU).commRingCatIsoToRingEquiv
  let eBAlg : Γ(N, V) ≃ₐ[A] integralClosure A S :=
    { eB with commutes' := fun a => normalizeMap_app_chart_compat C U hU a }
  exact eBAlg.trans eA.mapIntegralClosure

end Negativity
