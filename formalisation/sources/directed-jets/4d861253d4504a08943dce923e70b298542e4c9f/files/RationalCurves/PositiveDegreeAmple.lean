import RationalCurves.ClosedSubcurve
import RationalCurves.StrictCurveCriterion

/-! Positivity of degree gives ampleness on a projective integral curve.
Use all closed curves and the same function-field multiplier on both sides. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3600

variable (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsIntegral X]

theorem ample_positive (hp : IsProjectiveOver K X) (hx : topologicalKrullDim X = 1)
    (L : X.Modules) [L.IsLineBundle] {d : ℤ}
    (hL : HasCurveModuleDegree (asCurve K X) L d) (hd : 0 < d) : IsAmple L := by
  obtain ⟨hs,H,hH,hA⟩ := (isProjectiveOver_iff_isProper_and_isAmple K X).mp hp
  have := properFieldScheme_isNoetherian (X ↘ Spec (CommRingCat.of K))
  let c := deg (asCurve K X) hx.le H
  let m := c.toNat + 1
  refine Positivity.ample_test K hp L H hA m (Nat.succ_pos _) ?_
  intro Y _ _ _ _ i _ hi hY
  have := dominant_subcurve i hY hx
  rw [one_mul,along_pow,finite_degree (asCurve K Y) (asCurve K X) hY.le hx.le i hi.comp_over H,
    finite_along (asCurve K Y) (asCurve K X) hY.le hx.le i hi.comp_over L hL, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  change c ≤ (m : ℤ) * d
  exact (show c ≤ (m : ℤ) by unfold m; omega).trans (le_mul_of_one_le_right
    (Int.natCast_nonneg _) (by omega))

end
end RationalCurves.CurveDegree
