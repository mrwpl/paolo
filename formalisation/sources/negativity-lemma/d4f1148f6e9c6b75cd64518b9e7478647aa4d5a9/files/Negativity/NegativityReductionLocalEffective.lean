import Negativity.DegreeSemanticEffectiveCurveDegree
import Negativity.DegreeSemanticStrictPositivity
import Negativity.ProjectivitySemanticSchemeHartogs

/-! Effective Cartier restriction only needs coefficientwise effectivity on
an open neighborhood of the curve image.  This is suited to a principal
adjustment made over an affine neighborhood of an exceptional center. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.equation_mem_stalkRegularSubring_of_effective_on_open
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (V : Y.Opens)
    (heffV : ∀ w : Y, w ∈ V → 0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (y z : Y) (hz : z ∈ P.chart y) (hzV : z ∈ V) :
    P.equation y ∈ stalkRegularSubring Y z := by
  apply normalScheme_mem_stalkRegularSubring_of_ord_nonneg_on_open
    hnormalY _ (P.equation_ne_zero y) (P.chart y ⊓ V) z ⟨hz, hzV⟩
  intro w hw _
  have hord := P.order_eq y w hw.1
  have hnonneg := heffV w hw.2
  rw [hord] at hnonneg
  exact_mod_cast hnonneg

theorem CartierPresentation.effective_localEquation_pulledOrder_nonneg_on_open
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (V : Y.Opens)
    (heffV : ∀ w : Y, w ∈ V → 0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (i : C ⟶ Y) (havoid : P.GenericImageAvoidsSupport i)
    (c : C) (hc : coheight c = 1) (hcV : i.base c ∈ V) :
    0 ≤ C.ord
      (pullbackRegularUnitAt i (genericPoint C) (P.equation (i.base c))
        (P.equation_isRegularUnitAt_generic_of_avoids i havoid
          (i.base c) (P.generic_mem_chart_of_mem i c (i.base c)
            (P.mem_chart (i.base c))))) c := by
  have hreg : P.equation (i.base c) ∈ stalkRegularSubring Y (i.base c) :=
    P.equation_mem_stalkRegularSubring_of_effective_on_open
      hnormalY V heffV (i.base c) (i.base c) (P.mem_chart _) hcV
  exact pullbackRegularUnitAt_generic_order_nonneg i c hc
    (P.equation (i.base c)) hreg _

theorem CartierPresentation.canonicalPullbackDivisor_effective_on_open
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (V : Y.Opens)
    (heffV : ∀ w : Y, w ∈ V → 0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (i : C ⟶ Y) (himage : ∀ c : C, i.base c ∈ V)
    (havoid : P.GenericImageAvoidsSupport i) :
    Effective (P.canonicalPullbackDivisor i havoid) := by
  intro c
  by_cases hc : coheight c = 1
  · rw [P.canonicalPullbackDivisor_apply i havoid c]
    exact_mod_cast P.effective_localEquation_pulledOrder_nonneg_on_open
      hnormalY V heffV i havoid c hc (himage c)
  · have hz : (((P.canonicalPullbackDivisor i havoid : QWeilDivisor C) :
        AlgebraicCycle C ℚ) c) = 0 := by
      by_contra hne
      have hco : coheight c = 1 :=
        (P.canonicalPullbackDivisor i havoid).property hne
      exact hc hco
    rw [hz]

theorem CartierPresentation.associatedNormalizedDegree_pos_of_effective_on_open
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (V : Y.Opens)
    (heffV : ∀ w : Y, w ∈ V → 0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (i : C ⟶ Y) (himage : ∀ c : C, i.base c ∈ V)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (havoid : P.GenericImageAvoidsSupport i)
    (hzero :
      letI : IsNoetherian C := noetherian_of_proper_over_field C sC
      P.canonicalPullbackDivisor i havoid ≠ 0) :
    0 < P.associatedNormalizedDegree i sC hC := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  rw [P.associatedNormalizedDegree_eq_canonicalPullbackDegree i sC hC havoid]
  exact curveWeilDegree_pos_of_effective_ne_zero sC hC _
    (P.canonicalPullbackDivisor_effective_on_open
      hnormalY V heffV i himage havoid) hzero

end Negativity
