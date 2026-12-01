import Negativity.DegreeSemanticAmbientPullbackDivisorCoefficient
import Negativity.DegreeSemanticAmbientPullbackTransition
import Negativity.DegreeNormalizedSheafCharacterization

/-! On the intrinsic normalization of any proper integral curve, every
codimension-one coefficient of the project's normalized divisor is the
Stacks meromorphic-section order of the genuine pulled associated sheaf. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Divisors

namespace Negativity

universe u

theorem CartierPresentation.normalizedDivisor_eq_pulledMeromorphicOrder
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
    letI : IsFinite (normalizeMap C) :=
      normalizeMap_isFinite_of_proper_curve k C sC hC
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    letI : IsNoetherian (normalizeScheme C) :=
      normalizeScheme_isNoetherian_of_proper_curve k C sC hC
    let j := normalizeMap C ≫ i
    let y₀ := j.base (genericPoint (normalizeScheme C))
    let N := (Scheme.Modules.pullback j).obj P.associatedModuleSheaf
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      (normalizeScheme C).sheaf.obj (normalizeScheme C).ringCatSheaf.property N :=
      P.pullbackAssociatedModuleSheaf_stacksIsInvertible j
    ∀ Z : AlgebraicGeometry.PrimeDivisor (normalizeScheme C),
      ((P.associatedRationalSectionDivisorFrom j y₀ (P.mem_chart y₀) :
        QWeilDivisor (normalizeScheme C)) :
        AlgebraicCycle (normalizeScheme C) ℚ) Z.genericPoint =
      (orderOfVanishingMeromorphic (normalizeScheme C) N
        (P.pullbackAssociated_meromorphicFrame j y₀ (P.mem_chart y₀))
        (P.pullbackAssociated_meromorphicFrame_regular j y₀ (P.mem_chart y₀)) Z : ℚ) := by
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  dsimp only
  intro Z
  let j := normalizeMap C ≫ i
  let y₀ := j.base (genericPoint (normalizeScheme C))
  obtain ⟨W, V, hηW, hWcharts, hηV, hVpre⟩ :=
    P.exists_affine_transition_neighborhood j y₀ (P.mem_chart y₀) Z.genericPoint
  exact P.associatedDivisor_eq_pulledMeromorphicOrder j y₀
    (P.mem_chart y₀) Z W (hWcharts.trans inf_le_left)
    (hWcharts.trans inf_le_right) hηW

end Negativity
