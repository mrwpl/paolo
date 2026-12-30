import RationalCurves.NumericalAmpleStep

/-! Removing a single ample factor, with the universal closed-curve test spelled out. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

theorem drop_ample_expanded (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsIntegral X]
    (hp : IsProjectiveOver K X) (A T H : X.Modules)
    [A.IsLineBundle] [T.IsLineBundle] [H.IsLineBundle]
    (ht : IsAmple T) (hh : IsAmple H) (e : Scheme.Modules.tensor A H ≅ T)
    (b : ℤ) (hb : (X.dimension : ℤ) < b)
    (w : ∀ Y : Scheme.{u}, ∀ [Y.Over (Spec (CommRingCat.of K))],
      ∀ [IsIntegral Y] [IsNoetherian Y] [IsProper (Y ↘ Spec (CommRingCat.of K))],
      ∀ i : Y ⟶ X, ∀ [IsClosedImmersion i] [i.IsOver (Spec (CommRingCat.of K))],
      ∀ hY : topologicalKrullDim Y = 1,
        b * CurveDegree.deg (CurveDegree.asCurve K Y) hY.le ((Scheme.Modules.pullback i).obj H) ≤
        CurveDegree.deg (CurveDegree.asCurve K Y) hY.le ((Scheme.Modules.pullback i).obj T)) :
    IsAmple A :=
  drop_ample K hp A T H ht hh e b hb w

#check drop_ample_expanded
#check Positivity.ample_pole
#check Positivity.common_power
#print axioms Positivity.ample_power
#print axioms Positivity.ample_root
#print axioms Positivity.common_power
#print axioms Positivity.Tests.power
#print axioms Positivity.Tests.restrict
#print axioms Positivity.drop_iso
#print axioms Positivity.multiple_drop
#print axioms Positivity.ample_pole
#print axioms Positivity.scheme_dimension
#print axioms Positivity.drop_ample
#print axioms drop_ample_expanded
end
end RationalCurves
