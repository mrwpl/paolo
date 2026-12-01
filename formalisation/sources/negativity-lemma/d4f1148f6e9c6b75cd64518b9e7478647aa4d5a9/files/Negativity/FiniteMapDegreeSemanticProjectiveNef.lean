import Negativity.FiniteMapDegreeSemanticClosedFiberNef
import Negativity.Projectivity

/-! The closed-fiber-curve nef test applies to the exact project's
projective-morphism class, since projective morphisms are proper. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

theorem isNefOver_iff_closedFiberCurves_of_projective
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {f : Y ⟶ X} [IsProjectiveMorphism f]
    (D : QWeilDivisor Y) :
    IsNefOver f D ↔ IsNefOverClosedFiberCurves f D := by
  letI : IsSeparated f := inferInstance
  letI : LocallyOfFiniteType f := inferInstance
  exact isNefOver_iff_closedFiberCurves D

end Negativity
