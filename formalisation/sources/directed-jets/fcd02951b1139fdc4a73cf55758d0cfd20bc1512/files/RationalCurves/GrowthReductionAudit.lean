import RationalCurves.GrowthReduction

/-! Add dimensions after twisting the exact sequence, retaining
the initial field in the dimensions and no uniform Serre postulate. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem additive_expanded (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [IsNoetherian X] (hp : IsProjectiveOver K X) (T : X.Modules) [T.IsLineBundle]
    (ht : IsAmple T) (S : ShortComplex X.Modules) [S.X₁.IsCoherent] [S.X₂.IsCoherent]
    (hS : S.ShortExact) :
    ∃ N : ℕ, ∀ n ≥ N, Module.finrank K (sheafCohomology X
      (Scheme.Modules.tensor S.X₂ (tensorPow T n)) 0) =
      Module.finrank K (sheafCohomology X (Scheme.Modules.tensor S.X₁ (tensorPow T n)) 0) +
      Module.finrank K (sheafCohomology X (Scheme.Modules.tensor S.X₃ (tensorPow T n)) 0) := by
  have he := Positivity.sizes_add K hp T ht hS
  have hh : ∀ᶠ n in Filter.atTop, Positivity.count K (Scheme.Modules.tensor S.X₂ (tensorPow T n)) =
      Positivity.count K (Scheme.Modules.tensor S.X₁ (tensorPow T n)) +
      Positivity.count K (Scheme.Modules.tensor S.X₃ (tensorPow T n)) :=
    Filter.Germ.coe_eq.mp he
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hh
  refine ⟨N,fun n hn => ?_⟩
  have e := hN n hn
  unfold Positivity.count at e
  exact_mod_cast e

#check additive_expanded
#check Positivity.cost_add
#check Positivity.growth_from_components
#print axioms Positivity.count_add_iso
#print axioms Positivity.count_bound_iso
#print axioms Positivity.coherent_right
#print axioms Positivity.count_tensor_add
#print axioms Positivity.count_tensor_bound
#print axioms Positivity.count_tensor_zero
#print axioms Positivity.sizes
#print axioms Positivity.cost
#print axioms Positivity.sizes_iso
#print axioms Positivity.cost_iso
#print axioms Positivity.sizes_zero
#print axioms Positivity.cost_zero
#print axioms Positivity.sizes_shift
#print axioms Positivity.swap
#print axioms Positivity.cost_shift
#print axioms Positivity.sizes_add
#print axioms Positivity.sizes_tensor_add
#print axioms Positivity.cost_add
#print axioms Positivity.Lower
#print axioms Positivity.growth_from_components
#print axioms additive_expanded

end
end RationalCurves
