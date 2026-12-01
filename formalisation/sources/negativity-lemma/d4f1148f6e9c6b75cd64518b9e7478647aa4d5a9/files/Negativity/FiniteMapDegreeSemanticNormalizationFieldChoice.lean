import Negativity.FiniteMapDegreeSemanticNormalizationChartGeneric
import Negativity.NormalizationFiniteGenericBirational

/-! The generic field equivalence of an intrinsic normalization is
independent of which nonempty affine chart is used to construct it. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem normalizeFunctionFieldEquiv_affine_choice
    (B : Scheme.{u}) [IsIntegral B] [QuasiSeparatedSpace B]
    (U V : B.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    [Nonempty U] [Nonempty V] :
    letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
    normalizeFunctionFieldEquiv_of_affineOpen B U hU =
      normalizeFunctionFieldEquiv_of_affineOpen B V hV := by
  letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
  let eU := normalizeFunctionFieldEquiv_of_affineOpen B U hU
  let eV := normalizeFunctionFieldEquiv_of_affineOpen B V hV
  apply RingEquiv.ext
  intro x
  apply (normalizeFunctionFieldHom B).injective
  calc
    normalizeFunctionFieldHom B (eU x) = x := by
      rw [normalizeFunctionFieldHom_eq_equiv_symm B U hU]
      exact eU.symm_apply_apply x
    _ = normalizeFunctionFieldHom B (eV x) := by
      rw [normalizeFunctionFieldHom_eq_equiv_symm B V hV]
      exact (eV.symm_apply_apply x).symm

end Negativity
