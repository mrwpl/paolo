import RationalCurves.CutSectionDegree

/-! Independent expansion of the eventual length-degree equality. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem sizes_cut_expanded (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
    [IsIntegral X] [IsProper (X ↘ Spec (CommRingCat.of K))]
    (hp : IsProjectiveOver K X) (h : topologicalKrullDim X = 1)
    (T : X.Modules) [T.IsLineBundle] (ht : IsAmple T) (D : EffectiveCartierDivisor X)
    (hi : topologicalKrullDim D.idealSheaf.subscheme ≤ 0) :
    ∀ᶠ n : ℕ in Filter.atTop, (Module.finrank K
      (sheafCohomology X (Scheme.Modules.tensor
        ((Scheme.Modules.pushforward D.idealSheaf.subschemeι).obj
          (SheafOfModules.unit D.idealSheaf.subscheme.ringCatSheaf)) (tensorPow T n)) 0) : ℤ)
      = CurveDegree.deg (CurveDegree.asCurve K X) h.le D.lineBundle :=
  Filter.Germ.coe_eq.mp (sizes_cut_curve K hp h T ht D hi)

#check sizes_cut_expanded
#check Positivity.small_push
#check Positivity.small_degree
#print axioms Positivity.small_univ
#print axioms Positivity.small_dimension
#print axioms Positivity.small_generic
#print axioms Positivity.small_points
#print axioms Positivity.small_coeff
#print axioms Positivity.small_degree
#print axioms Positivity.cutModule
#print axioms Positivity.small_push
#print axioms Positivity.sizes_cut_curve
#print axioms sizes_cut_expanded
end
end RationalCurves
