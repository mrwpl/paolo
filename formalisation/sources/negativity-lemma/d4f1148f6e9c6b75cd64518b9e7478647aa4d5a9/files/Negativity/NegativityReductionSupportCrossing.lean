import Negativity.NegativityReductionCrossingDivisor
import Negativity.DegreeLocalUnitSpread

/-! The genuine support of an effective Cartier presentation consists of
points where its regular local equation is not a unit. If a curve meets
this support away from its generic point, the pulled canonical Cartier
section has a nonzero zero divisor, even when the curve is singular. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

def CartierPresentation.effectiveSupport
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) : Set Y :=
  {y | P.equation y ∈ stalkRegularSubring Y y ∧
    ¬ IsRegularUnitAt (P.equation y) y}

theorem CartierPresentation.exists_nonunit_pulled_localEquation_of_meets_effectiveSupport
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (c : C)
    (hmeet : i.base c ∈ P.effectiveSupport) :
    ∃ U : Y.Opens, ∃ hy : i.base c ∈ U, ∃ a : Γ(Y, U),
      (letI : Nonempty U := ⟨⟨i.base c, hy⟩⟩
       Y.germToFunctionField U a) = P.equation (i.base c) ∧
      ¬ IsUnit (i.stalkMap c
        (Y.presheaf.germ U (i.base c) hy a)) := by
  let y := i.base c
  obtain ⟨hreg, hnonunitAt⟩ := hmeet
  obtain ⟨U, _, hyU, a, ha⟩ :=
    exists_local_regular_representative Y hreg ⊤ trivial
  letI : Nonempty U := ⟨⟨y, hyU⟩⟩
  have hmap : algebraMap (Y.presheaf.stalk y) Y.functionField
      (Y.presheaf.germ U y hyU a) = P.equation y := by
    rw [Y.algebraMap_germ_eq_germToFunctionField hyU a]
    exact ha
  have hnotunitTarget :
      ¬ IsUnit (Y.presheaf.germ U y hyU a) := by
    intro hu
    apply hnonunitAt
    apply isRegularUnitAt_of_stalkUnit Y hu.unit
    simpa only [hu.unit_spec] using hmap
  have hnotunitSource :
      ¬ IsUnit (i.stalkMap c (Y.presheaf.germ U y hyU a)) := by
    intro hu
    exact hnotunitTarget ((isUnit_map_iff (i.stalkMap c).hom
      (Y.presheaf.germ U y hyU a)).mp hu)
  exact ⟨U, hyU, a, ha, hnotunitSource⟩

theorem CartierPresentation.canonicalPullbackDivisor_ne_zero_of_meets_effectiveSupport
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (havoid : P.GenericImageAvoidsSupport i)
    (c : C) (hc : coheight c = 1)
    (hmeet : i.base c ∈ P.effectiveSupport) :
    P.canonicalPullbackDivisor i havoid ≠ 0 := by
  obtain ⟨U, hyU, a, ha, hnotunit⟩ :=
    P.exists_nonunit_pulled_localEquation_of_meets_effectiveSupport i c hmeet
  exact P.canonicalPullbackDivisor_ne_zero_of_nonunit_crossing
    i havoid c hc U hyU a ha hnotunit

end Negativity
