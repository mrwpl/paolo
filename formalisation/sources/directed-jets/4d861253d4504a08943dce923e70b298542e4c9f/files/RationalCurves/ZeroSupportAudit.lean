import RationalCurves.ZeroSupportCount

/-! Zero-dimensional supports, counted with scheme-theoretic length. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem zero_support_expanded (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X] (hp : IsProjectiveOver K X)
    (T : X.Modules) [T.IsLineBundle] (ht : IsAmple T)
    {A : Set X} (hA : IsClosed A) (ha : topologicalKrullDim A ≤ 0)
    (s : Finset X) (hs : ∀ x, x ∈ s ↔ x ∈ A) (F : X.Modules) [F.IsCoherent]
    (hf : F.support ⊆ A) :
    ∀ᶠ n : ℕ in Filter.atTop, count K (Scheme.Modules.tensor F (tensorPow T n)) =
      ∑ x ∈ s, ((Module.length (X.presheaf.stalk x) (F.stalk x)).toNat : ℤ) :=
  Filter.Germ.coe_eq.mp (zero_sum K hp T ht hA ha s hs F hf)

#check zero_support_expanded
#check Positivity.count_unit
#check Positivity.estimate_point
#print axioms Positivity.coherent_unit
#print axioms Positivity.scalarMap
#print axioms Positivity.count_unit
#print axioms Positivity.count_point
#print axioms Positivity.sizes_closed_point
#print axioms Positivity.sizes_point
#print axioms Positivity.estimate_point
#print axioms Positivity.height_zero
#print axioms Positivity.zero_sum
#print axioms zero_support_expanded

end
end RationalCurves
