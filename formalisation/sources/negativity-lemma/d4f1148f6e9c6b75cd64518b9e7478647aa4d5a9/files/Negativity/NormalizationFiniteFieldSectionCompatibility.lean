import Negativity.NormalizationFinitePreimageNonempty
import Negativity.NormalizationFiniteGenericField

/-! The field equivalence between an integral curve and its normalization
respects pullback of regular functions on affine charts. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

/-- On an affine chart, the normalization field equivalence sends the generic
germ of a pulled-back regular function to the original generic germ. -/
theorem normalizeFunctionFieldEquiv_apply_pulledSection
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (a : Γ(C, U)) :
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    letI : Nonempty ((normalizeMap C) ⁻¹ᵁ U) :=
      normalizeMap_preimage_nonempty C U
    (normalizeFunctionFieldEquiv_of_affineOpen C U hU)
      (((normalizeScheme C).germToFunctionField ((normalizeMap C) ⁻¹ᵁ U)).hom
        (((normalizeMap C).app U).hom a)) =
      (C.germToFunctionField U).hom a := by
  let f := genericToScheme C
  let N := f.normalization
  let V := f.fromNormalization ⁻¹ᵁ U
  letI : IsIntegral N := normalizeScheme_isIntegral C
  letI : Nonempty V := normalizeMap_preimage_nonempty C U
  let A := Γ(C, U)
  let S := Γ(Spec C.functionField, f ⁻¹ᵁ U)
  let eS : S ≃+* C.functionField := genericSectionRingEquiv C U
  letI : Field S := (eS.isField (Field.toIsField C.functionField)).toField
  letI : Algebra A S := (f.app U).hom.toAlgebra
  let B := integralClosure A S
  letI : IsFractionRing A C.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen C U hU
  let eA : S ≃ₐ[A] C.functionField :=
    { eS with commutes' := fun r => genericApp_value C U r }
  letI : IsFractionRing A S := IsFractionRing.of_algEquiv eA.symm
  letI : IsFractionRing B S :=
    integralClosure.isFractionRing_of_finite_extension S S
  letI : IsFractionRing Γ(N, V) N.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen N V
      (hU.preimage f.fromNormalization)
  let eB : Γ(N, V) ≃+* B :=
    (f.normalizationObjIso hU).commRingCatIsoToRingEquiv
  let eK : N.functionField ≃ₐ[ℤ] S :=
    IsFractionRing.algEquivOfAlgEquiv eB.toIntAlgEquiv
  have happ : eB ((f.fromNormalization.app U).hom a) = algebraMap A B a :=
    normalizeMap_app_chart_compat C U hU a
  have heK : eK ((N.germToFunctionField V).hom
      ((f.fromNormalization.app U).hom a)) =
      algebraMap B S (eB ((f.fromNormalization.app U).hom a)) := by
    change (IsFractionRing.algEquivOfAlgEquiv eB.toIntAlgEquiv)
      (algebraMap Γ(N, V) N.functionField ((f.fromNormalization.app U).hom a)) =
        algebraMap B S (eB ((f.fromNormalization.app U).hom a))
    exact IsFractionRing.algEquivOfAlgEquiv_algebraMap
      (K := N.functionField) (L := S)
      (h := eB.toIntAlgEquiv) ((f.fromNormalization.app U).hom a)
  have heS : eS (algebraMap B S (algebraMap A B a)) =
      (C.germToFunctionField U).hom a := by
    change eS ((f.app U).hom a) = (C.germToFunctionField U).hom a
    change (Scheme.ΓSpecIso C.functionField).hom
      ((Spec C.functionField).presheaf.map
        (eqToHom (genericToScheme_preimage_eq_top C U).symm).op
          ((f.app U).hom a)) = (C.germToFunctionField U).hom a
    exact genericApp_value C U a
  change (eK.trans eS.toIntAlgEquiv)
    ((N.germToFunctionField V).hom ((f.fromNormalization.app U).hom a)) =
      (C.germToFunctionField U).hom a
  rw [AlgEquiv.trans_apply, heK, happ]
  exact heS

end Negativity
