import RationalCurves.SectionAvoidance

/-! Audit the simultaneous nonvanishing and inverse-twist bound on a
possibly nonreduced projective scheme. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

theorem cost_bound_expanded (K : Type u) [Field K] [Infinite K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
    (hp : IsProjectiveOver K X) (F H : X.Modules) [F.IsCoherent] [H.IsLineBundle]
    (hf : ∀ x : X, ∃ s : Γ(H,⊤), x ∈ H.nonvanishingLocus s) :
    (Module.finrank K (sheafCohomology X (Scheme.Modules.tensor F (dual H)) 0) : ℤ) ≤
      (Module.finrank K (sheafCohomology X F 0) : ℤ) := count_inverse K F H hp hf

#check cost_bound_expanded
#check Positivity.detect
#check Positivity.avoid
#print axioms Positivity.finitely_detect
#print axioms Positivity.avoid_proper
#print axioms Positivity.localCondition
#print axioms Positivity.detect
#print axioms Positivity.avoid
#print axioms Positivity.count_free
#print axioms Positivity.count_inverse
#print axioms cost_bound_expanded
end
end RationalCurves
