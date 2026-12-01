import Negativity.FiniteMapDegreeSemanticPullbackUnitComp

/-! Functoriality of the concrete Cartier transition pullback under a
dominant finite-curve map. No support-avoidance condition is used. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.transitionPullback_comp_dominant
    {C B Y : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (f : C ⟶ B) (i : B ⟶ Y)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (x : C) (y y' : Y)
    (hyB : i.base (f.base x) ∈ P.chart y)
    (hyB' : i.base (f.base x) ∈ P.chart y')
    (hyC : (f ≫ i).base x ∈ P.chart y)
    (hyC' : (f ≫ i).base x ∈ P.chart y') :
    dominantFunctionFieldHom f hmap
      (P.transitionPullback i (f.base x) y y' hyB hyB') =
      P.transitionPullback (f ≫ i) x y y' hyC hyC' := by
  unfold CartierPresentation.transitionPullback
  exact pullbackRegularUnitAt_comp_dominant f i hmap x
    (P.equation y / P.equation y')
    (P.transition y y' (i.base (f.base x)) hyB hyB')
    (P.transition y y' ((f ≫ i).base x) hyC hyC')

end Negativity
