import Negativity.FiniteMapDegreeSemanticNormalizationChartOverBase
import Negativity.NormalizationFiniteGenericField
import Negativity.NormalizationFinitePreimageNonempty

/-! The integral-closure chart equivalence agrees with the actual generic
germ of a regular section on the normalized curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizationChartIntegralClosureEquiv_coe_eq_genericGerm
    (B : Scheme.{u}) [IsIntegral B] [QuasiSeparatedSpace B]
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (s : Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U)) :
    letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
    letI : Nonempty ((normalizeMap B) ⁻¹ᵁ U) :=
      normalizeMap_preimage_nonempty B U
    letI : Algebra Γ(B, U)
        Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U) :=
      ((normalizeMap B).app U).hom.toAlgebra
    ((normalizationChartIntegralClosureEquiv B U hU s :
      integralClosure Γ(B, U) B.functionField) : B.functionField) =
      (normalizeFunctionFieldEquiv_of_affineOpen B U hU)
        (((normalizeScheme B).germToFunctionField ((normalizeMap B) ⁻¹ᵁ U)).hom s) := by
  let f := genericToScheme B
  let N := f.normalization
  let V := f.fromNormalization ⁻¹ᵁ U
  letI : IsIntegral N := normalizeScheme_isIntegral B
  letI : Nonempty V := normalizeMap_preimage_nonempty B U
  let A := Γ(B, U)
  let S := Γ(Spec B.functionField, f ⁻¹ᵁ U)
  let eS : S ≃+* B.functionField := genericSectionRingEquiv B U
  letI : Field S := (eS.isField (Field.toIsField B.functionField)).toField
  letI : Algebra A S := (f.app U).hom.toAlgebra
  let T := integralClosure A S
  letI : Algebra A Γ(N, V) := (f.fromNormalization.app U).hom.toAlgebra
  let eB : Γ(N, V) ≃+* T :=
    (f.normalizationObjIso hU).commRingCatIsoToRingEquiv
  letI : IsFractionRing A B.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen B U hU
  let eA : S ≃ₐ[A] B.functionField :=
    { eS with commutes' := fun r => genericApp_value B U r }
  letI : IsFractionRing A S := IsFractionRing.of_algEquiv eA.symm
  letI : IsFractionRing T S :=
    integralClosure.isFractionRing_of_finite_extension S S
  letI : IsFractionRing Γ(N, V) N.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen N V
      (hU.preimage f.fromNormalization)
  let eK : N.functionField ≃ₐ[ℤ] S :=
    IsFractionRing.algEquivOfAlgEquiv eB.toIntAlgEquiv
  change (eS ((eB s : T) : S)) =
    (eK.trans eS.toIntAlgEquiv) ((N.germToFunctionField V).hom s)
  rw [AlgEquiv.trans_apply]
  change eS ((eB s : T) : S) = eS (eK ((N.germToFunctionField V).hom s))
  exact congrArg eS (IsFractionRing.algEquivOfAlgEquiv_algebraMap
    (K := N.functionField) (L := S)
    (h := eB.toIntAlgEquiv) s).symm

end Negativity
