import Negativity.ProjectivitySemanticStacksTensorRestrict
import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialize.Basic

/-! The Cartier chart generator gives an explicit Stacks sectionwise trivialization. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace Negativity

universe u

/-- The inverse Cartier equation is a natural basis on every subopen of its chart. -/
def CartierPresentation.stacksChartTrivialization
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y : Y) :
    Stacks.SheafDescent.Trivialization Y.presheaf
      P.associatedModuleSheaf.val (P.chart y) := by
  refine { θ := ?_, θ_naturality := ?_ }
  · intro W h
    exact (P.associatedChartSectionsEquivAll y h.le).symm
  · intro W W' h h' m
    let eW := P.associatedChartSectionsEquivAll y h.le
    let eW' := P.associatedChartSectionsEquivAll y (h'.le.trans h.le)
    apply eW'.injective
    have hn := P.associatedChartSectionsEquivAll_restrict y h' h.le (eW.symm m)
    change eW' (eW'.symm (P.associatedModuleSheaf.presheaf.map h'.op m)) =
      eW' (Y.presheaf.map h'.op (eW.symm m))
    rw [eW'.apply_symm_apply]
    change P.associatedModuleSheaf.presheaf.map h'.op (eW (eW.symm m)) =
      eW' (Y.presheaf.map h'.op (eW.symm m)) at hn
    calc
      P.associatedModuleSheaf.presheaf.map h'.op m =
          P.associatedModuleSheaf.presheaf.map h'.op (eW (eW.symm m)) :=
        congrArg _ (eW.apply_symm_apply m).symm
      _ = eW' (Y.presheaf.map h'.op (eW.symm m)) := hn

end Negativity
