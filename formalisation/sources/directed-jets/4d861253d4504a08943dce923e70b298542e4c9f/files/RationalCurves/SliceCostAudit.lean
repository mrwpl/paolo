import RationalCurves.TotalSliceCost

/-! Audit production of the nonzero section of the precise residual line. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

theorem total_section_expanded (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X] [IsIntegral X]
    (hp : IsProjectiveOver K X)
    (T H A : X.Modules) [T.IsLineBundle] [H.IsLineBundle] [A.IsLineBundle]
    (ht : IsAmple T) (ha : IsAmple H) (ft : Free T) (fa : Free H)
    (e : Scheme.Modules.tensor T (dual H) ≅ A)
    (b : ℤ) (w : Tests K T H b) (d : ℕ) (hd : topologicalKrullDim X = d)
    (hb : (d : ℤ) < b) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : Γ(Scheme.Modules.tensor (dual H) (tensorPow A n),⊤), t ≠ 0 :=
  gain K hp T H A ht ha ft fa e b w d hd hb

#check total_section_expanded
#check Positivity.one_cost
#check Positivity.all_costs
#print axioms Positivity.fall
#print axioms Positivity.fall_zero
#print axioms Positivity.fall_succ
#print axioms Positivity.final_fall
#print axioms Positivity.fall_le
#print axioms Positivity.one_cost
#print axioms Positivity.all_costs
#print axioms Positivity.gain
#print axioms total_section_expanded
end
end RationalCurves
