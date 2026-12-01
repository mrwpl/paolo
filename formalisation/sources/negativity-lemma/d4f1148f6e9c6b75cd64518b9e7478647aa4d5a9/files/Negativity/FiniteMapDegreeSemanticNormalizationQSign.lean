import Negativity.FiniteMapDegreeSemanticNormalizationPositive

/-! A finite dominant cover of a possibly singular proper integral curve
preserves and reflects the sign of the genuine Q-Cartier normalized degree. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedNormalizedDegree_qIndex_nonneg_iff_singularTarget
    {k : Type u} [Field k]
    {C B Y : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (n : ℕ) (_hn : 0 < n)
    (P : CartierPresentation (n • D))
    (f : C ⟶ B) [IsFinite f]
    (i : B ⟶ Y)
    (sB : B ⟶ Spec (.of k)) [IsProper sB]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (hC : Order.krullDim C = 1) (hB : Order.krullDim B = 1) :
    0 ≤ P.associatedNormalizedDegree (f ≫ i) (f ≫ sB) hC / (n : ℚ) ↔
      0 ≤ P.associatedNormalizedDegree i sB hB / (n : ℚ) := by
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
  rw [P.associatedNormalizedDegree_finiteDominant_scalar_singularTarget
    f i sB hmap hC hB]
  rw [mul_div_assoc]
  exact mul_nonneg_iff_of_pos_left
    (dominantNormalizationLift_functionField_degree_pos f sB hmap hC hB)

end Negativity
