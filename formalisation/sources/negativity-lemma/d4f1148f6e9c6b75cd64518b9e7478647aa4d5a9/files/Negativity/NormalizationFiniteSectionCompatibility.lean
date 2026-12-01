import Negativity.NormalizationFiniteGenericMap

/-! Compatibility of affine sections with the intrinsic normalization chart. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Pullback of an affine function to the normalization corresponds exactly to
the inclusion of the function into its integral closure. -/
theorem normalizeMap_app_chart_compat
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) :
    let f := genericToScheme C
    let A := Γ(C, U)
    let S := Γ(Spec C.functionField, f ⁻¹ᵁ U)
    letI : Algebra A S := (f.app U).hom.toAlgebra
    ∀ a : A,
      (f.normalizationObjIso hU).hom ((f.fromNormalization.app U).hom a) =
        algebraMap A (integralClosure A S) a := by
  dsimp only
  intro a
  let f := genericToScheme C
  letI : Algebra Γ(C, U) Γ(Spec C.functionField, f ⁻¹ᵁ U) :=
    (f.app U).hom.toAlgebra
  have h := f.fromNormalization_app hU
  have ha := congrArg (fun g : Γ(C, U) ⟶
      Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U) => g a) h
  have hb := congrArg (fun x : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U) =>
      (f.normalizationObjIso hU).hom x) ha
  simpa using hb

end Negativity
