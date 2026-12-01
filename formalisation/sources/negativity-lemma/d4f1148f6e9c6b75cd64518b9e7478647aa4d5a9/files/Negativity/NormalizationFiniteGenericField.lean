import Negativity.NormalizationFiniteContractedCurve
import Negativity.NormalizationAffineIntegrallyClosed
import Mathlib.RingTheory.Localization.Integral

/-! The function field of the intrinsic normalization, computed on a
nonempty affine chart, is canonically isomorphic to the original function
field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u


/-- The function fields of an integral scheme and its intrinsic normalization
are isomorphic, as witnessed by an affine chart and its integral-closure ring.
This is the field-level birationality needed for degree comparison. -/
def normalizeFunctionFieldEquiv_of_affineOpen
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    (normalizeScheme C).functionField ≃+* C.functionField := by
  let f := genericToScheme C
  let N := f.normalization
  let V := f.fromNormalization ⁻¹ᵁ U
  letI : IsIntegral N := normalizeScheme_isIntegral C
  letI : Surjective f.fromNormalization := normalizeMap_surjective C
  have hV : Nonempty V := by
    obtain ⟨x⟩ := (inferInstance : Nonempty U)
    obtain ⟨y, hy⟩ := f.fromNormalization.surjective x.1
    refine ⟨⟨y, ?_⟩⟩
    change f.fromNormalization y ∈ U
    rw [hy]
    exact x.2
  letI : Nonempty V := hV
  have hVaff : IsAffineOpen V := hU.preimage f.fromNormalization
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
    @AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen N
      (normalizeScheme_isIntegral C) V hVaff hV
  let eB : Γ(N, V) ≃+* B :=
    (f.normalizationObjIso hU).commRingCatIsoToRingEquiv
  let eK : N.functionField ≃ₐ[ℤ] S :=
    IsFractionRing.algEquivOfAlgEquiv eB.toIntAlgEquiv
  exact (eK.trans eS.toIntAlgEquiv).toRingEquiv

end Negativity
