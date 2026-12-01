import Negativity.DegreeSemanticAssociatedBirational
import Negativity.DegreeNormalizedSigned

/-! The intrinsic normalized transition degree equals the actual signed
associated-Cartier rational-section degree on the original singular
proper curve. This identifies the previously provisional normalized
candidate with the conventional Cartier line-bundle cocycle degree. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem CartierPresentation.associatedNormalizedDegree_eq_signedCurveDegree
    {k : Type u} [Field k]
    {C Y : Scheme.{u}} [IsIntegral C]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    letI : IsNoetherian C := noetherian_of_proper_over_field C sC
    P.associatedNormalizedDegree i sC hC =
      P.associatedRationalSectionDegreeFrom i sC
        (i.base (genericPoint C)) (P.mem_chart _) := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  let N := normalizeScheme C
  letI : IsIntegral N := normalizeScheme_isIntegral C
  letI : IsNoetherian N :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  let f := normalizeMap C
  letI : IsProper (f ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  letI : Surjective f := normalizeMap_surjective C
  haveI : IsDominant f := inferInstance
  have hmap : f (genericPoint N) = genericPoint C := dominant_map_genericPoint f
  let y₀ := i.base (genericPoint C)
  have h₀C : i.base (genericPoint C) ∈ P.chart y₀ := P.mem_chart y₀
  have hbir := P.associatedDegree_normalization_eq i sC hC y₀ h₀C
  have hy₀ : (f ≫ i).base (genericPoint N) = y₀ := by
    change i.base (f.base (genericPoint N)) = i.base (genericPoint C)
    rw [hmap]
  change P.associatedRationalSectionDegreeFrom (f ≫ i) (f ≫ sC)
      ((f ≫ i).base (genericPoint N)) (P.mem_chart _) =
    P.associatedRationalSectionDegreeFrom i sC y₀ h₀C
  dsimp only at hbir
  simpa only [hy₀] using hbir

end Negativity
