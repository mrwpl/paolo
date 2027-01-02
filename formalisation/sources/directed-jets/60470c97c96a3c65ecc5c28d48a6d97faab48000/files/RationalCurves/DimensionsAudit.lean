import RationalCurves.EffectiveCurveDegree
import RationalCurves.ClosedDimensions

/-! Expand the dimension bound and the effective divisor comparison
over the initial field. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem count_expanded (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    (hp : IsProjectiveOver K X) {S : ShortComplex X.Modules} [S.X₂.IsCoherent]
    (hS : S.ShortExact)
    (h : ∀ p : ℕ, 0 < p → Subsingleton (Sheaf.H S.X₁.toAddCommGrpSheaf p)) :
    Module.finrank K (sheafCohomology X S.X₂ 0) =
      Module.finrank K (sheafCohomology X S.X₁ 0) + Module.finrank K (sheafCohomology X S.X₃ 0) := by
  have hh := Positivity.count_add K hp hS h
  unfold Positivity.count at hh
  exact_mod_cast hh

theorem curve_cycle_expanded (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsIntegral X] [IsNoetherian X]
    [IsProper (X ↘ Spec (CommRingCat.of K))] (h : topologicalKrullDim X = 1)
    (D : EffectiveCartierDivisor X) :
    Intersection.HasCurveModuleDegree (⟨X,X ↘ Spec (CommRingCat.of K)⟩ :
      AlgebraicGeometry.Proj.SchemeOver K) D.lineBundle
      (AlgebraicCycle.degree (k := K) (D.idealSheaf.cycle 0)) := by
  rw [← CurveDegree.effective h D]
  exact CurveDegree.spec _ h.le _

#check curve_cycle_expanded
#check count_expanded
#check Positivity.count_projection
#check Positivity.count_bound
#print axioms CurveDegree.asCurve
#print axioms CurveDegree.effective
#print axioms Positivity.count
#print axioms Positivity.count_nonnegative
#print axioms Positivity.finite
#print axioms Positivity.count_pos
#print axioms Positivity.count_le
#print axioms Positivity.count_iso
#print axioms Positivity.count_range
#print axioms Positivity.count_bound
#print axioms Positivity.count_add
#print axioms Positivity.count_push
#print axioms Positivity.count_projection
#print axioms Positivity.count_unit_projection
#print axioms Positivity.count_zero
#print axioms count_expanded
#print axioms curve_cycle_expanded

end
end RationalCurves
