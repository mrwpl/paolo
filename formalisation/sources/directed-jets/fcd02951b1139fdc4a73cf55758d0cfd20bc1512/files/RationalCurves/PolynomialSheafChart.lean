import RationalCurves.WeightedSheafExterior

/-! Coordinates on the sheaf of weighted tensors on the opens
carrying frames. -/

open AlgebraicGeometry CategoryTheory Opposite Module
open scoped Classical
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2400

variable {X : Scheme.{u}} {A B C : X.Opens} {J : Type v} {k r : ℕ} [NeZero k]
namespace Weights
variable (W : Weights k) (m : ℕ) {M : X.Modules} {U V : X.Opens}
  (b : BundleFrame M U (Fin r)) (c : BundleFrame M V (Fin r))
  (a : A ≤ U) (d : A ≤ V)

def chart :
    Γ(W.weightedSheaf M r m,A) ≃ₗ[Γ(X,A)] W.space Γ(X,A) r m :=
  (W.tensorSection m ⟨b.restrict a⟩).symm.trans (W.tensorEquiv m (b.basis A a))

theorem chart_res (h : B ≤ A) (s : Γ(W.weightedSheaf M r m,A)) :
    W.chart m b (h.trans a) ((W.weightedSheaf M r m).res h s) =
      W.restrictPolynomial (restriction h) m r (W.chart m b a s) := by
  let u : RankOn M A r := ⟨b.restrict a⟩
  obtain ⟨x,rfl⟩ := (W.tensorSection m u).surjective s
  rw [W.tensorSection_res]
  simp only [chart,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact Subtype.ext (W.sumRes_map m u h b a x)

theorem chart_change (s : Γ(W.weightedSheaf M r m,A)) :
    W.chart m c d s =
      W.pull m ((b.basis A a).toMatrix (c.basis A d)) (W.chart m b a s) :=
  W.tensor_change (b.basis A a) (c.basis A d) m _
end Weights
end
end RationalCurves
