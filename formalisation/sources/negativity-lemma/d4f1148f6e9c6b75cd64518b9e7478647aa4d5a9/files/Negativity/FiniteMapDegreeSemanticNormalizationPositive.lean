import Negativity.FiniteMapDegreeSemanticNormalizationScalar

/-! The scalar in the singular-target normalization degree law is strictly
positive, over arbitrary fields including inseparable extensions. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem dominantNormalizationLift_functionField_degree_pos
    {k : Type u} [Field k]
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B) [IsFinite f]
    (sB : B ⟶ Spec (.of k)) [IsProper sB]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (hC : Order.krullDim C = 1) (hB : Order.krullDim B = 1) :
    letI : IsProper (f ≫ sB) := inferInstance
    letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (f ≫ sB)
    letI : QuasiSeparatedSpace B := quasiSeparatedSpace_of_quasiSeparated sB
    letI : IsFinite (normalizeMap C) :=
      normalizeMap_isFinite_of_proper_curve k C (f ≫ sB) hC
    letI : IsFinite (normalizeMap B) :=
      normalizeMap_isFinite_of_proper_curve k B sB hB
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
    let hg := dominantNormalizationLift_genericPoint f hmap
    letI : Algebra (normalizeScheme B).functionField
        (normalizeScheme C).functionField :=
      dominantFunctionFieldAlgebra (dominantNormalizationLift f hmap) hg
    0 < (Module.finrank (normalizeScheme B).functionField
      (normalizeScheme C).functionField : ℚ) := by
  letI : IsProper (f ≫ sB) := inferInstance
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (f ≫ sB)
  letI : QuasiSeparatedSpace B := quasiSeparatedSpace_of_quasiSeparated sB
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C (f ≫ sB) hC
  letI : IsFinite (normalizeMap B) :=
    normalizeMap_isFinite_of_proper_curve k B sB hB
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_proper_curve k C (f ≫ sB) hC
  let g := dominantNormalizationLift f hmap
  let hg := dominantNormalizationLift_genericPoint f hmap
  letI : IsProper g :=
    dominantNormalizationLift_isProper_of_proper_curves k f (f ≫ sB) sB rfl hC hB hmap
  letI : IsFinite g := isFinite_of_dominant_proper_curves
    (normalizeScheme_krullDim_eq_one C hC)
    (normalizeScheme_krullDim_eq_one B hB) g hg
  letI : Algebra (normalizeScheme B).functionField
      (normalizeScheme C).functionField := dominantFunctionFieldAlgebra g hg
  exact_mod_cast finiteDominant_functionField_degree_pos_global g hg

end Negativity
