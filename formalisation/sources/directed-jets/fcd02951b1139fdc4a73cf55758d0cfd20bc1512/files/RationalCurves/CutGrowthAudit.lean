import RationalCurves.CutGrowth

/-! A genuine forward difference of dimensions agrees with the section
count on the cut for every sufficiently large index. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem sized_difference_expanded (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X] (hp : IsProjectiveOver K X)
    (T : X.Modules) [T.IsLineBundle] (ht : IsAmple T)
    (D : EffectiveCartierDivisor X) (e : D.lineBundle ≅ T) :
    ∀ᶠ n : ℕ in Filter.atTop,
      count K (Scheme.Modules.tensor (𝟙_ X.Modules) (tensorPow T (n+1))) -
      count K (Scheme.Modules.tensor (𝟙_ X.Modules) (tensorPow T n)) =
      count K (Scheme.Modules.tensor ((Scheme.Modules.pushforward D.idealSheaf.subschemeι).obj
        (SheafOfModules.unit D.idealSheaf.subscheme.ringCatSheaf)) (tensorPow T (n+1))) :=
  Filter.Germ.coe_eq.mp (diff_sizes K hp T ht D e)

#check sized_difference_expanded
#check Positivity.diff_cost
#check Positivity.cut_growth
#check Positivity.first_degree
#print axioms Positivity.cut_sequence
#print axioms Positivity.cut_additive
#print axioms Positivity.restriction_iso
#print axioms Positivity.sizes_cut
#print axioms Positivity.cost_cut
#print axioms Positivity.cost_on
#print axioms Positivity.remove_inverse
#print axioms Positivity.diff_sizes
#print axioms Positivity.diff_cost
#print axioms Positivity.iter_shift
#print axioms Positivity.Growth.shifted
#print axioms Positivity.cut_growth
#print axioms Positivity.cut_cost_degree
#print axioms Positivity.first_degree
#print axioms sized_difference_expanded
end
end RationalCurves
