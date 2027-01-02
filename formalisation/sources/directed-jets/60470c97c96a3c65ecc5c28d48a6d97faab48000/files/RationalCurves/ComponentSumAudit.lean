import RationalCurves.ComponentSum

/-! Expand both conditions on the invariant, the dimension of each point
and the precise multiplicity on its reduced closure. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem component_expanded {X : Scheme.{u}} [IsNoetherian X] {T : Set X} {d : ℕ}
    {B : Type*} [AddCommGroup B] (hT : IsClosed T) (hd : topologicalKrullDim T ≤ (d : WithBot ℕ∞))
    (v : X.Modules → B)
    (ha : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
      S.X₁.support ⊆ T → S.X₂.support ⊆ T → S.X₃.support ⊆ T →
      v S.X₂ = v S.X₁ + v S.X₃)
    (hl : ∀ F : X.Modules, F.IsCoherent → F.support ⊆ T →
      (∀ x ∈ F.support, topologicalKrullDim (closure {x} : Set X) ≠ d) → v F = 0) :
    ∃ s : Finset X,
      (∀ x, x ∈ s ↔ x ∈ T ∧ topologicalKrullDim (closure {x} : Set X) = d) ∧
      ∀ F : X.Modules, F.IsCoherent → F.support ⊆ T →
        v F = ∑ x ∈ s, (Module.length (X.presheaf.stalk x) (F.stalk x)).toNat •
          v ((Scheme.Modules.pushforward (X.pointClosureι x)).obj
            (SheafOfModules.unit (X.pointClosure x).ringCatSheaf)) := by
  classical
  have h := Positivity.finite_setOf_dim_closure_eq hT hd
  refine ⟨h.toFinset,fun x => h.mem_toFinset,fun F hF hi => ?_⟩
  exact Positivity.component_sum hT hd h.toFinset (fun x => h.mem_toFinset) v ha hl F hi

#check Positivity.additive_vanish
#check Positivity.component_sum
#check component_expanded
#print axioms Positivity.topologicalKrullDim_mono
#print axioms Positivity.eq_of_specializes_of_dim_closure_eq
#print axioms Positivity.eq_of_mem_closure_of_dim_closure_eq
#print axioms Positivity.finite_setOf_dim_closure_eq
#print axioms Positivity.mult
#print axioms Positivity.mult_zero
#print axioms Positivity.mult_pos
#print axioms Positivity.mult_add_of_shortExact
#print axioms Positivity.Adds
#print axioms Positivity.Below
#print axioms Positivity.below_inside
#print axioms Positivity.additive_vanish
#print axioms Positivity.component_sum
#print axioms component_expanded

end
end RationalCurves
