import RationalCurves.TwistMatrix

/-! The determinant of a twist as a global isomorphism of sheaves. -/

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

def compare (a : A ≤ U) :
    Γ(moduleExteriorPower X (moduleTensor M L) r,A) ≃ₗ[Γ(X,A)]
      Γ(moduleTensor (moduleExteriorPower X M r) (moduleTensorPower L r),A) :=
  (frame b l).detChart.comparison (b.detChart.tensor (l.power r)) a

theorem independent (c : BundleFrame M V (Fin r)) (t : LineChart L V) (a : A ≤ U) (d : A ≤ V) :
    compare b l a = compare c t d :=
  Weights.same_line_transition ((frame b l).detChart.coord _ a) ((frame c t).detChart.coord _ d)
    ((b.detChart.tensor (l.power r)).coord _ a) ((c.detChart.tensor (t.power r)).coord _ d) _
    (det_change b l c t a d) (tensor_change b l c t a d)

variable (L) [L.IsLineBundle] (hr : BundleRank M r)

def comparison (hr : BundleRank M r) : BasisComparison (moduleExteriorPower X (moduleTensor M L) r)
    (moduleTensor (moduleExteriorPower X M r) (moduleTensorPower L r)) where
  good A := RankOn M A r ∧ Nonempty (LineChart L A)
  down a h := ⟨a.1.mono h,⟨subchart (Classical.choice a.2) h⟩⟩
  cover := common (L := L) hr
  linear _ a := compare (Classical.choice a.1) (Classical.choice a.2) le_rfl
  comm a h s := by
    rw [independent _ _ (Classical.choice a.1) (Classical.choice a.2) _ h]
    exact LineChart.comparison_res _ _ le_rfl h s

def determinant (hr : BundleRank M r) :
    moduleExteriorPower X (moduleTensor M L) r ≅
      moduleTensor (moduleExteriorPower X M r) (moduleTensorPower L r) :=
  (comparison L hr).iso

end
end RationalCurves.Twist
