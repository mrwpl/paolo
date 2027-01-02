import RationalCurves.MixedSerre

/-! Check the bound for all positive cohomological degrees at once.
No smoothness, reducedness, or local freeness of F is imposed. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem mixed_vanishing_expanded {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (A B F : X.Modules) [A.IsLineBundle] [B.IsLineBundle] [F.IsCoherent]
    (h : ∀ x ∈ F.support, IsAmple ((Scheme.Modules.pullback (X.pointClosureι x)).obj A) ∧
      IsAmple ((Scheme.Modules.pullback (X.pointClosureι x)).obj B)) :
    ∃ N : ℕ, ∀ a b : ℕ, N ≤ a+b → ∀ p : ℕ, 0 < p →
      Subsingleton (Sheaf.H (Scheme.Modules.tensor F
        (Scheme.Modules.tensor (tensorPow A a) (tensorPow B b))).toAddCommGrpSheaf p) :=
  Positivity.mixed_on_support f A B F h

#check Positivity.mixed_integral
#check Positivity.mixed_serre
#check mixed_vanishing_expanded
#print axioms mixed_vanishing_expanded
#print axioms Positivity.multiply
#print axioms Positivity.multiply_app
#print axioms Positivity.multiply_bijective
#print axioms Positivity.twist
#print axioms Positivity.leftStep
#print axioms Positivity.raise_left
#print axioms Positivity.bound_rows
#print axioms Positivity.sum_threshold
#print axioms Positivity.row_serre
#print axioms Positivity.col_serre
#print axioms Positivity.mixed_integral
#print axioms Positivity.mixed_on_support
#print axioms Positivity.mixed_serre

end
end RationalCurves
