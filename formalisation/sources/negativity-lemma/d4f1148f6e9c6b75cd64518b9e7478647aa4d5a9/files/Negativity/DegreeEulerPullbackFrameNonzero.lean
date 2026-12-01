import Negativity.DegreeSemanticAmbientPullbackStalkBasis
import Negativity.DegreeSemanticAmbientPullbackGenericFrame

/-! The generic Cartier frame of the actual pulled associated sheaf is
nonzero, including for maps whose images lie in the ambient divisor support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.pullbackAssociated_genericFrame_ne_zero
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y₀ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    P.pullbackAssociated_genericFrame i y₀ h₀ ≠ 0 := by
  have hbasis := P.pullbackAssociated_chart_stalkBasis
    i y₀ (genericPoint C) h₀
  intro hzero
  have h10 : (1 : C.presheaf.stalk (genericPoint C)) = 0 := by
    apply hbasis.injective
    simpa [CartierPresentation.pullbackAssociated_genericFrame, hzero]
  exact one_ne_zero h10

end Negativity
