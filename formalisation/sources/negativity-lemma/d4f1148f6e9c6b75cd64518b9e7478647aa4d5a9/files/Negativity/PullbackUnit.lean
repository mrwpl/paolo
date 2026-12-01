import Negativity.LineBundle
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! The canonical structure-module pullback along any scheme morphism. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace Negativity

/-- Inverse image of opens preserves the terminal open. -/
private theorem opensMap_preservesTerminal {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesLimit (Functor.empty.{0} (TopologicalSpace.Opens Y))
      (TopologicalSpace.Opens.map f.base) := by
  apply preservesTerminal_of_iso
  have hY : (⊤_ TopologicalSpace.Opens Y) = (⊤ : TopologicalSpace.Opens Y) := by
    apply le_antisymm le_top
    exact leOfHom (terminalIsTerminal.from _)
  have hX : (⊤_ TopologicalSpace.Opens X) = (⊤ : TopologicalSpace.Opens X) := by
    apply le_antisymm le_top
    exact leOfHom (terminalIsTerminal.from _)
  exact eqToIso (by rw [hY, hX, TopologicalSpace.Opens.map_top])

/-- Pullback of the structure module is the structure module, even if the
morphism's image lies inside the support of a Cartier divisor. -/
def pullbackUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  letI : PreservesLimit (Functor.empty.{0} (TopologicalSpace.Opens Y))
      (TopologicalSpace.Opens.map f.base) := opensMap_preservesTerminal f
  letI : (TopologicalSpace.Opens.map f.base).Final := inferInstance
  let m := SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom
  let isoProof : IsIso m :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal f.toRingCatSheafHom
  exact @asIso _ _ _ _ m isoProof

end Negativity

