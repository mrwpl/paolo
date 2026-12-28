import RationalCurves.TwistedFrame

/-! Change of basis on overlaps for a twist and its determinant. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module Opposite
open scoped TensorProduct
universe u
namespace RationalCurves.Twist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2900

variable {X : Scheme.{u}} {M L : X.Modules} {U A B V : X.Opens} {r : ℕ}
  (b : BundleFrame M U (Fin r)) (l : LineChart L U)

variable (c : BundleFrame M V (Fin r)) (t : LineChart L V) (a : A ≤ U) (d : A ≤ V)

theorem scalar (y : Γ(L,A)) :
    t.coord A d y = t.coord A d (l.generator a) * l.coord A a y := by
  calc
    _ = t.coord A d (l.coord A a y • l.generator a) := congrArg _ (l.expand a y).symm
    _ = _ := by rw [_root_.map_smul,smul_eq_mul,mul_comm]

theorem matrix :
    ((frame c t).basis A d).toMatrix ((frame b l).basis A a) =
      t.coord A d (l.generator a) • (c.basis A d).toMatrix (b.basis A a) := by
  ext i j
  rw [Basis.toMatrix_apply, Matrix.smul_apply, Basis.toMatrix_apply]
  change (c.basis A d).repr (remove c t d (basis b l a j)) i = _
  rw [basis_apply,remove_pure,_root_.map_smul,Finsupp.smul_apply]

theorem det_change (s : Γ(moduleExteriorPower X (moduleTensor M L) r,A)) :
    (frame c t).detChart.coord A d s =
      (((c.basis A d).toMatrix (b.basis A a)).det * t.coord A d (l.generator a) ^ r) *
        (frame b l).detChart.coord A a s := by
  rw [(frame b l).det_change (frame c t) a d, matrix, Matrix.det_smul,
    Fintype.card_fin, mul_comm (_ ^ r)]

theorem tensor_change
    (s : Γ(moduleTensor (moduleExteriorPower X M r) (moduleTensorPower L r),A)) :
    (c.detChart.tensor (t.power r)).coord A d s =
      (((c.basis A d).toMatrix (b.basis A a)).det * t.coord A d (l.generator a) ^ r) *
        (b.detChart.tensor (l.power r)).coord A a s :=
  b.detChart.tensor_change (l.power r) c.detChart (t.power r) a d _ _ (b.det_change c a d)
    (l.power_change t a d _ (scalar l t a d) r) s

end
end RationalCurves.Twist
