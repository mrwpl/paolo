import Negativity.DegreeCartierNegation
import Negativity.DegreeNormalizedSigned

/-! Negating a Cartier cocycle reverses its signed rational-section
divisor and hence its degree on proper integral curves. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.neg_transitionPullback
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (c : C)
    (y y' : Y) (hy : i.base c ∈ P.chart y)
    (hy' : i.base c ∈ P.chart y') :
    P.neg.transitionPullback i c y y' hy hy' =
      (P.transitionPullback i c y y' hy hy')⁻¹ := by
  have hratio : (P.equation y)⁻¹ / (P.equation y')⁻¹ =
      (P.equation y / P.equation y')⁻¹ := by
    field_simp [P.equation_ne_zero y, P.equation_ne_zero y']
  unfold CartierPresentation.transitionPullback
  change pullbackRegularUnitAt i c
    ((P.equation y)⁻¹ / (P.equation y')⁻¹) _ =
    (pullbackRegularUnitAt i c (P.equation y / P.equation y') _)⁻¹
  have hinv := pullbackRegularUnitAt_inv i c
    (P.equation y / P.equation y')
    (div_ne_zero (P.equation_ne_zero y) (P.equation_ne_zero y'))
    (P.transition y y' (i.base c) hy hy')
  simpa only [hratio] using hinv

/-- The order attached to an inverse Cartier cocycle changes sign. -/
theorem CartierPresentation.neg_associatedRationalSectionOrderFrom
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) :
    P.neg.associatedRationalSectionOrderFrom i y₀ h₀ c =
      -P.associatedRationalSectionOrderFrom i y₀ h₀ c := by
  let y := i.base c
  let hη : i.base (genericPoint C) ∈ P.chart y :=
    P.generic_mem_chart_of_mem i c y (P.mem_chart y)
  change C.ord (P.neg.transitionPullback i (genericPoint C) y₀ y h₀ hη)⁻¹ c =
    -C.ord (P.transitionPullback i (genericPoint C) y₀ y h₀ hη)⁻¹ c
  rw [P.neg_transitionPullback i (genericPoint C) y₀ y h₀ hη]
  simp only [inv_inv]
  rw [schemeOrd_inv C _
    (P.transitionPullback_ne_zero i (genericPoint C) y₀ (i.base c) h₀
      (P.generic_mem_chart_of_mem i c (i.base c) (P.mem_chart (i.base c)))) c]
  simp only [neg_neg, y]

/-- On every integral Noetherian curve, the signed divisor of an inverse
Cartier cocycle is the negative of the original signed divisor. -/
theorem CartierPresentation.neg_associatedRationalSectionDivisorFrom
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    P.neg.associatedRationalSectionDivisorFrom i y₀ h₀ =
      -P.associatedRationalSectionDivisorFrom i y₀ h₀ := by
  ext c
  have hL := (P.neg).associatedRationalSectionDivisorFrom_apply i y₀ h₀ c
  have hR := P.associatedRationalSectionDivisorFrom_apply i y₀ h₀ c
  calc
    ((P.neg.associatedRationalSectionDivisorFrom i y₀ h₀ : QWeilDivisor C) :
        AlgebraicCycle C ℚ) c =
        (P.neg.associatedRationalSectionOrderFrom i y₀ h₀ c : ℚ) := hL
    _ = -(P.associatedRationalSectionOrderFrom i y₀ h₀ c : ℚ) := by
      rw [P.neg_associatedRationalSectionOrderFrom i y₀ h₀ c]
      norm_cast
    _ = ((-P.associatedRationalSectionDivisorFrom i y₀ h₀ : QWeilDivisor C) :
        AlgebraicCycle C ℚ) c := by
      simpa only [AddSubgroup.coe_neg, Function.locallyFinsuppWithin.coe_neg,
        Pi.neg_apply] using congrArg Neg.neg hR.symm

/-- Signed degree reverses under negation of an honest Cartier cocycle. -/
theorem CartierPresentation.neg_associatedRationalSectionDegreeFrom
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    P.neg.associatedRationalSectionDegreeFrom i sC y₀ h₀ =
      -P.associatedRationalSectionDegreeFrom i sC y₀ h₀ := by
  unfold CartierPresentation.associatedRationalSectionDegreeFrom
  rw [P.neg_associatedRationalSectionDivisorFrom i y₀ h₀]
  exact curveWeilDegree_neg sC _

/-- Inverting the honest Cartier cocycle reverses its signed degree on the
finite intrinsic normalization of any proper integral curve. -/
theorem CartierPresentation.neg_associatedNormalizedDegree
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    P.neg.associatedNormalizedDegree i sC hC =
      -P.associatedNormalizedDegree i sC hC := by
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  letI : IsProper (normalizeMap C ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  let j := normalizeMap C ≫ i
  have h := P.neg_associatedRationalSectionDegreeFrom j
    (normalizeMap C ≫ sC) (j.base (genericPoint (normalizeScheme C)))
    (P.mem_chart _)
  simpa [CartierPresentation.associatedNormalizedDegree, j] using h

end Negativity
