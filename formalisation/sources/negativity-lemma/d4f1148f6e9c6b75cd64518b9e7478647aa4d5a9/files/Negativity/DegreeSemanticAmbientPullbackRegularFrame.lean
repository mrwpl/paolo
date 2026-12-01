import Negativity.DegreeSemanticAmbientPullbackStalkBasis
import Negativity.DegreeSemanticAmbientPullbackGenericFrame

/-! The pulled Cartier generic frame defines a regular meromorphic section
of the actual pulled invertible sheaf, even when the morphism is nondominant. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.pullbackAssociated_meromorphicFrame_regular
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y₀ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    IsRegularMeromorphicSection C.sheaf
      ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf)
      (P.pullbackAssociated_meromorphicFrame i y₀ h₀) := by
  let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  letI : N.IsQuasicoherent := isQuasicoherent_of_isInvertible N
  have hbasis :=
    P.pullbackAssociated_chart_stalkBasis i y₀ (genericPoint C) h₀
  change IsRegularMeromorphicSection C.sheaf N
    (meromorphicSectionOfConstantGenericStalk C N
      (P.pullbackAssociated_genericFrame i y₀ h₀))
  exact isRegularMeromorphicSection_meromorphicSectionOfConstantGenericStalk
    C N hbasis.injective

end Negativity
