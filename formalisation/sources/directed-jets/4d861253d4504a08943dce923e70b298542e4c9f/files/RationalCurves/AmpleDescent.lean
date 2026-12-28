import RationalCurves.LargeAbsoluteTwist

/-! Undo an ample perturbation one factor at a time. A fixed
multiplicative margin in the test is obtained by taking a power. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

open CurveDegree
variable (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsIntegral X]
  (hp : IsProjectiveOver K X) (L H : X.Modules) [L.IsLineBundle] [H.IsLineBundle] (hH : IsAmple H)

include hp hH in
theorem ample_descent (b : ℤ) (hb : (X.dimension : ℤ) < b) (w : Tests K L H b) :
    IsAmple L := by
  obtain ⟨p,ht⟩ := large_absolute L H hH
  induction p with
  | zero => exact IsAmple.of_iso (tensorUnitIso L) ht
  | succ p ih =>
    apply ih
    exact drop_ample K hp _ _ H ht hH (plus_next L H p) b hb (plus_test L H hH w (p+1))

variable {K L H}

theorem Tests.scale {m : ℕ} (w : Tests K (tensorPow L m) H 1) (b : ℕ) :
    Tests K (tensorPow L (m*b)) H (b : ℤ) := by
  intro Y _ _ _ _ i _ _ hy
  have h := w Y i hy
  rw [one_mul,along_pow] at h
  rw [along_pow,Nat.cast_mul,mul_comm (m:ℤ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg b)

variable (K L H)
include hp hH in
theorem ample_test (m : ℕ) (hm : 0 < m) (w : Tests K (tensorPow L m) H 1) :
    IsAmple L := by
  let b := X.dimension + 1
  have e : (X.dimension : ℤ) < (b : ℤ) := by exact_mod_cast Nat.lt_succ_self _
  exact ample_root L _ (Nat.mul_pos hm (Nat.succ_pos _))
    (ample_descent K hp _ H hH b e (Tests.scale w b))

end
end RationalCurves.Positivity
