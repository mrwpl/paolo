import RationalCurves.AmpleCutSupport

/-! Independent dimension check on the support of the pushed structure module. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem ample_cut_expanded (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X] [IsIntegral X]
    (hp : IsProjectiveOver K X) {d : ℕ}
    (hd : topologicalKrullDim X = ((d+1 : ℕ) : WithBot ℕ∞))
    (L : X.Modules) [L.IsLineBundle] (ha : IsAmple L)
    (s : Γ(L,⊤)) (hs : s ≠ 0) :
    ∃ D : EffectiveCartierDivisor X, Nonempty (D.lineBundle ≅ L) ∧
      topologicalKrullDim ((Scheme.Modules.pushforward D.idealSheaf.subschemeι).obj
          (SheafOfModules.unit D.idealSheaf.subscheme.ringCatSheaf)).support = d := by
  obtain ⟨D,e,h⟩ := ample_cut K hp hd L ha s hs
  exact ⟨D,e,(cut_dimension D.idealSheaf).trans h⟩

#check ample_cut_expanded
#check Positivity.trivial_small
#check Positivity.cut_coherent
#print axioms Positivity.scalars_bijective
#print axioms Positivity.trivial_power
#print axioms Positivity.affine_chart
#print axioms Positivity.trivial_small
#print axioms Positivity.cut_nonempty
#print axioms Positivity.divisor_dimension
#print axioms Positivity.ample_cut
#print axioms Positivity.cut_coherent
#print axioms Positivity.cut_support
#print axioms Positivity.cut_dimension
#print axioms ample_cut_expanded
end
end RationalCurves
