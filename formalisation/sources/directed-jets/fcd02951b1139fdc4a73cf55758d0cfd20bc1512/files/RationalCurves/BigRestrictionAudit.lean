import RationalCurves.BigOnIntegralSupports

/-! Check the support criterion, expanding the difference bundle
and the actual restriction condition. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem ample_by_section_expanded {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f] [IsIntegral X]
    (A H : X.Modules) [A.IsLineBundle] [H.IsLineBundle] (hH : IsAmple H)
    (hA : ∀ y : X, genericPoint X ∉ closure {y} →
      IsAmple ((Scheme.Modules.pullback (X.pointClosureι y)).obj A))
    (h : ∃ q : ℕ, 0 < q ∧ ∃ s : Γ(Scheme.Modules.tensor (dual H) (tensorPow A q),⊤), s ≠ 0) :
    IsAmple A := by
  obtain ⟨q,hq,s,hs⟩ := h
  exact Positivity.ample_of_section f A H hH hA q hq s hs

#check Positivity.diagonal_serre
#check Positivity.lift_restriction
#check Positivity.ample_of_section
#check ample_by_section_expanded
#print axioms Positivity.difference
#print axioms Positivity.cancel
#print axioms Positivity.removeH
#print axioms Positivity.rightStep
#print axioms Positivity.exchange
#print axioms Positivity.diagonal
#print axioms Positivity.diagonal_serre
#print axioms Positivity.lift_top
#print axioms Positivity.lift_restriction
#print axioms Positivity.global_frame
#print axioms Positivity.pointIdeal
#print axioms Positivity.coherent_pointIdeal
#print axioms Positivity.point_subsingleton
#print axioms Positivity.lift_point
#print axioms Positivity.closed_specialization
#print axioms Positivity.ample_from_points
#print axioms Positivity.generic_nonzero
#print axioms Positivity.ample_of_section
#print axioms ample_by_section_expanded

end
end RationalCurves
