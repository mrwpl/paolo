import Negativity.DegreeSemanticAmbientPullbackFramePullback
import Negativity.DegreeSemanticAmbientPullbackInvertible
import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularSectionExistence

/-! The reference Cartier chart defines a distinguished generic-stalk
frame of the genuine pulled associated sheaf, even for nondominant maps. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

def CartierPresentation.pullbackAssociated_genericFrame
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y₀ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf).presheaf.stalk
      (genericPoint C) :=
  ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf).presheaf.germ
    (i ⁻¹ᵁ P.chart y₀) (genericPoint C) h₀
    (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections
      i P.associatedModuleSheaf (P.chart y₀)
      (P.associatedChartSectionsEquivAll y₀ le_rfl 1))

/-- The meromorphic section of the genuine pulled sheaf whose generic value
is the pulled Cartier reference frame. -/
def CartierPresentation.pullbackAssociated_meromorphicFrame
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y₀ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    MeromorphicSection C.sheaf
      ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf) := by
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property
      ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf) :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  letI : ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf).IsQuasicoherent :=
    isQuasicoherent_of_isInvertible _
  exact meromorphicSectionOfConstantGenericStalk C _
    (P.pullbackAssociated_genericFrame i y₀ h₀)

end Negativity
