import RationalCurves.TestSchemeInduction

/-! Check reduction to integral test schemes of all dimensions at
most d. The outer support is allowed to carry embedded components. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem support_reduction_expanded (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X] (hp : IsProjectiveOver K X)
    (T H : X.Modules) [T.IsLineBundle] [H.IsLineBundle] (ht : IsAmple T)
    (b : ℤ) (d : ℕ) (hb : (d : ℤ) < b)
    (h : ∀ e : ℕ, e ≤ d → ∀ Y : Scheme.{u}, ∀ [Y.Over (Spec (CommRingCat.of K))],
      ∀ [IsIntegral Y], ∀ i : Y ⟶ X, ∀ [IsClosedImmersion i],
      ∀ [i.IsOver (Spec (CommRingCat.of K))], topologicalKrullDim Y = e →
        Estimate K ((Scheme.Modules.pullback i).obj T) ((Scheme.Modules.pullback i).obj H) b e)
    (F : X.Modules) [F.IsCoherent] (hd : topologicalKrullDim F.support = d) :
    ∃ N : ℕ, ∀ n ≥ N,
      ((n:ℤ)+1)*(count K (Scheme.Modules.tensor F (tensorPow T n)) -
        count K (Scheme.Modules.tensor (Scheme.Modules.tensor F (dual H)) (tensorPow T n))) <
      count K (Scheme.Modules.tensor F (tensorPow T n)) :=
  positive_tail (fun n => count K (Scheme.Modules.tensor F (tensorPow T n)))
    (fun n => count K (Scheme.Modules.tensor F (tensorPow T n)) -
      count K (Scheme.Modules.tensor (Scheme.Modules.tensor F (dual H)) (tensorPow T n))) (growth_induction K hp T H ht b d h F hd) hb

#check support_reduction_expanded
#check Positivity.growth_induction
#check Positivity.dimension_point
#print axioms Positivity.dimension_point
#print axioms Positivity.finite_support_dim
#print axioms Positivity.Growth.lower_lt
#print axioms Positivity.lower_of_induction
#print axioms Positivity.sizes_push
#print axioms Positivity.cost_push
#print axioms Positivity.Estimate
#print axioms Positivity.estimate_push
#print axioms Positivity.closure_dim
#print axioms Positivity.growth_induction
#print axioms support_reduction_expanded

end
end RationalCurves
