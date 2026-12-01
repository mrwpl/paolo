import Negativity.FiniteMapDegreeSemanticNormalizationGlobalOverBase
import Negativity.NormalizationFiniteConsequences

/-! The normalization lift of a finite dominant morphism of proper integral
curves is proper over an arbitrary base field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominantNormalizationLift_isProper_of_proper_curves
    (k : Type u) [Field k]
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (sB : B ⟶ Spec (.of k)) [IsProper sB]
    (hcomp : f ≫ sB = sC)
    (hC : Order.krullDim C = 1) (hB : Order.krullDim B = 1)
    (hmap : f.base (genericPoint C) = genericPoint B) :
    letI : IsFinite (normalizeMap C) :=
      normalizeMap_isFinite_of_proper_curve k C sC hC
    letI : IsFinite (normalizeMap B) :=
      normalizeMap_isFinite_of_proper_curve k B sB hB
    IsProper (dominantNormalizationLift f hmap) := by
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : IsFinite (normalizeMap B) :=
    normalizeMap_isFinite_of_proper_curve k B sB hB
  letI : IsProper (normalizeMap C ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  letI : IsProper (normalizeMap B ≫ sB) :=
    normalizeStructure_isProper_of_proper_curve k B sB hB
  have hproper : IsProper (dominantNormalizationLift f hmap ≫
      (normalizeMap B ≫ sB)) := by
    rw [← Category.assoc, dominantNormalizationLift_overBase,
      Category.assoc, hcomp]
    infer_instance
  letI := hproper
  exact IsProper.of_comp (dominantNormalizationLift f hmap)
    (normalizeMap B ≫ sB)

end Negativity
