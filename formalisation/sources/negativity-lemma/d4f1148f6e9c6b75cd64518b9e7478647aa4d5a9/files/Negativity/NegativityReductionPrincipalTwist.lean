import Negativity.PrincipalSupport
import Negativity.DegreePullbackUnitProducts
import Negativity.DegreeNormalizedSigned

/-! Multiplying every local Cartier equation by one nonzero global rational
function changes the Weil divisor by its principal divisor but preserves the
transition cocycle.  This is a possible route to the Negativity Lemma that
never separates a Q-Cartier divisor into Weil parts. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

/-- Principal twisting of an honest Cartier presentation, with the same
charts and hence the same line-bundle transition functions. -/
def CartierPresentation.addPrincipal
    {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    {D : QWeilDivisor Y}
    (P : CartierPresentation D) (h : Y.functionField) (hh : h ≠ 0) :
    CartierPresentation (D + principalQWeilDivisor Y h) where
  chart := P.chart
  mem_chart := P.mem_chart
  equation := fun y => P.equation y * h
  equation_ne_zero := fun y => mul_ne_zero (P.equation_ne_zero y) hh
  order_eq := by
    intro y z hz
    change ((D : AlgebraicCycle Y ℚ) z) + (Y.ord h z : ℚ) =
      (Y.ord (P.equation y * h) z : ℚ)
    rw [P.order_eq y z hz, Y.ord_mul (P.equation_ne_zero y) hh]
    simp
  transition := by
    intro y y' z hzy hzy'
    have hratio : (P.equation y * h) / (P.equation y' * h) =
        P.equation y / P.equation y' := by
      field_simp [P.equation_ne_zero y', hh]
    rw [hratio]
    exact P.transition y y' z hzy hzy'

theorem CartierPresentation.addPrincipal_transitionPullback
    {Y C : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (h : Y.functionField) (hh : h ≠ 0)
    (i : C ⟶ Y) (c : C) (y y' : Y)
    (hy : i.base c ∈ P.chart y) (hy' : i.base c ∈ P.chart y') :
    (P.addPrincipal h hh).transitionPullback i c y y' hy hy' =
      P.transitionPullback i c y y' hy hy' := by
  unfold CartierPresentation.transitionPullback
  apply pullbackRegularUnitAt_congr i c
  change (P.equation y * h) / (P.equation y' * h) =
    P.equation y / P.equation y'
  field_simp [P.equation_ne_zero y', hh]

/-- The actual associated-sheaf rational-section divisor on an integral
curve is unchanged by multiplying every Cartier equation by the same global
rational function.  The curve may lie in the support of either divisor. -/
theorem CartierPresentation.addPrincipal_associatedDivisorFrom
    {Y C : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (h : Y.functionField) (hh : h ≠ 0)
    (i : C ⟶ Y) (y₀ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    (P.addPrincipal h hh).associatedRationalSectionDivisorFrom i y₀ h₀ =
      P.associatedRationalSectionDivisorFrom i y₀ h₀ := by
  ext c
  rw [(P.addPrincipal h hh).associatedRationalSectionDivisorFrom_apply i y₀ h₀ c,
    P.associatedRationalSectionDivisorFrom_apply i y₀ h₀ c]
  unfold CartierPresentation.associatedRationalSectionOrderFrom
  have ht := P.addPrincipal_transitionPullback h hh i (genericPoint C) y₀
    (i.base c) h₀
    (P.generic_mem_chart_of_mem i c (i.base c) (P.mem_chart (i.base c)))
  exact congrArg (fun t : C.functionField => ((C.ord t⁻¹ c : ℤ) : ℚ)) ht

/-- Principal twisting preserves the genuine normalized Cartier-sheaf degree
on every proper integral curve, including curves contained in the original
divisor support. -/
theorem CartierPresentation.addPrincipal_associatedNormalizedDegree
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (h : Y.functionField) (hh : h ≠ 0)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    (P.addPrincipal h hh).associatedNormalizedDegree i sC hC =
      P.associatedNormalizedDegree i sC hC := by
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  letI : IsProper (normalizeMap C ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  unfold CartierPresentation.associatedNormalizedDegree
  exact congrArg (curveWeilDegree (normalizeMap C ≫ sC))
    (P.addPrincipal_associatedDivisorFrom h hh (normalizeMap C ≫ i)
      ((normalizeMap C ≫ i).base (genericPoint (normalizeScheme C)))
      (P.mem_chart _))

end Negativity
