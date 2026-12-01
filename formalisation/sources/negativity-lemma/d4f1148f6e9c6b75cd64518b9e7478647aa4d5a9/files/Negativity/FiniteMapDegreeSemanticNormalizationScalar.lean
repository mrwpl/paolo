import Negativity.FiniteMapDegreeSemanticNormalizationGlobalDominant
import Negativity.FiniteMapDegreeSemanticNormalizationGlobalProper
import Negativity.FiniteMapDegreeSemanticProperCurve
import Negativity.NormalizationFiniteDimensionExact
import Negativity.NormalizationChartStalk
import Negativity.DegreeSemanticNormalizedEqualsSigned

/-! Degree scaling for an arbitrary singular target proper integral curve,
using the actual morphism between finite intrinsic normalizations. The scalar
is the positive generic field degree of that normalized morphism. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedNormalizedDegree_finiteDominant_scalar_singularTarget
    {k : Type u} [Field k]
    {C B Y : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (f : C ⟶ B) [IsFinite f]
    (i : B ⟶ Y)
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
    P.associatedNormalizedDegree (f ≫ i) (f ≫ sB) hC =
      (Module.finrank (normalizeScheme B).functionField
        (normalizeScheme C).functionField : ℚ) *
        P.associatedNormalizedDegree i sB hB := by
  letI : IsProper (f ≫ sB) := inferInstance
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (f ≫ sB)
  letI : QuasiSeparatedSpace B := quasiSeparatedSpace_of_quasiSeparated sB
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C (f ≫ sB) hC
  letI : IsFinite (normalizeMap B) :=
    normalizeMap_isFinite_of_proper_curve k B sB hB
  let NC := normalizeScheme C
  let NB := normalizeScheme B
  letI : IsIntegral NC := normalizeScheme_isIntegral C
  letI : IsIntegral NB := normalizeScheme_isIntegral B
  letI : IsNoetherian NC :=
    normalizeScheme_isNoetherian_of_proper_curve k C (f ≫ sB) hC
  letI : IsNoetherian NB :=
    normalizeScheme_isNoetherian_of_proper_curve k B sB hB
  let g := dominantNormalizationLift f hmap
  let hg := dominantNormalizationLift_genericPoint f hmap
  letI : IsProper g :=
    dominantNormalizationLift_isProper_of_proper_curves k f (f ≫ sB) sB rfl hC hB hmap
  letI : IsProper (normalizeMap B ≫ sB) :=
    normalizeStructure_isProper_of_proper_curve k B sB hB
  letI : Algebra NB.functionField NC.functionField :=
    dominantFunctionFieldAlgebra g hg
  let iN := normalizeMap B ≫ i
  let sN := normalizeMap B ≫ sB
  let y₀ := iN.base (genericPoint NB)
  have h₀B : iN.base (genericPoint NB) ∈ P.chart y₀ := P.mem_chart _
  have h₀C : (g ≫ iN).base (genericPoint NC) ∈ P.chart y₀ := by
    change iN.base (g.base (genericPoint NC)) ∈ P.chart y₀
    rw [hg]
    exact h₀B
  have hscalar := P.associatedDegree_properDominant_scalar g iN sN hg
    (normalizeScheme_krullDim_eq_one C hC)
    (normalizeScheme_krullDim_eq_one B hB)
    (normalizeScheme_stalk_integrallyClosed B) y₀ h₀B h₀C
  -- Reexpress the two normalized degrees using the commuting normalization square.
  change P.associatedRationalSectionDegreeFrom (normalizeMap C ≫ (f ≫ i))
      (normalizeMap C ≫ (f ≫ sB))
      ((normalizeMap C ≫ (f ≫ i)).base (genericPoint NC)) (P.mem_chart _) =
    (Module.finrank NB.functionField NC.functionField : ℚ) *
      P.associatedRationalSectionDegreeFrom iN sN y₀ h₀B
  have hbase := dominantNormalizationLift_overBase f hmap
  have hi : g ≫ iN = normalizeMap C ≫ (f ≫ i) := by
    dsimp [g, iN]
    rw [← Category.assoc, hbase, Category.assoc]
  have hs : g ≫ sN = normalizeMap C ≫ (f ≫ sB) := by
    dsimp [g, sN]
    rw [← Category.assoc, hbase, Category.assoc]
  have hy₀ : (normalizeMap C ≫ (f ≫ i)).base (genericPoint NC) = y₀ := by
    rw [← hi]
    change iN.base (g.base (genericPoint NC)) = y₀
    rw [hg]
  simpa only [hi, hs, hy₀] using hscalar

end Negativity
