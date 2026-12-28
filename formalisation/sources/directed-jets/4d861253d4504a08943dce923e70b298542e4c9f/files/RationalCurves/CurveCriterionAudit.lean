import RationalCurves.StrictCurveCriterion

/-! A nonample line violates each fixed positive comparison against
an ample line on some actual integral closed curve over K. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

theorem strict_criterion_expanded (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsIntegral X] (hp : IsProjectiveOver K X)
    (L H : X.Modules) [L.IsLineBundle] [H.IsLineBundle] (hH : IsAmple H)
    (m : ℕ) (hm : 0 < m) (hn : ¬ IsAmple L) :
    ∃ R : AlgebraicGeometry.Proj.SchemeOver K, ∃ _h₁ : IsIntegral R.scheme,
    ∃ _h₂ : IsNoetherian R.scheme, ∃ _h₃ : IsProper R.toBase,
    ∃ hd : topologicalKrullDim R.scheme = 1,
    ∃ j : R.scheme ⟶ X, ∃ _ : IsClosedImmersion j,
      j ≫ (X ↘ Spec (CommRingCat.of K)) = R.toBase ∧
      m * CurveDegree.deg R hd.le ((Scheme.Modules.pullback j).obj L) <
        CurveDegree.deg R hd.le ((Scheme.Modules.pullback j).obj H) :=
  adverse_curve K hp L H hH m hm hn

#check strict_criterion_expanded
#check Positivity.ample_test
#check Positivity.adverse_curve
#print axioms Positivity.affine_free
#print axioms Positivity.affine_ample
#print axioms Positivity.plusLine
#print axioms Positivity.large_absolute
#print axioms Positivity.plus_next
#print axioms Positivity.plus_test
#print axioms Positivity.ample_descent
#print axioms Positivity.Tests.scale
#print axioms Positivity.ample_test
#print axioms Positivity.adverse_curve
#print axioms strict_criterion_expanded
end
end RationalCurves
