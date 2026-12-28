import RationalCurves.DirectionalReframing

/-! The frames determining the degree-one terms are the actual pulled
directions. The comparison makes no affineness or reducedness assumption
on the base change. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

open Jets Cone
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r : ℕ}


open MvPolynomial


open EtaleChart

theorem direction_change_checked {d : Data i} {n : ℕ}
    (P Q : d.Chart n r) [Smooth (π₁ d.equations)] {B : X.Opens}
    (a : B ≤ P.c.base) (b : B ≤ Q.c.base) {Y : Scheme.{u}} (l : Y ⟶ X)
    {A : Y.Opens} (h : A ≤ l ⁻¹ᵁ B) (j : Fin (d.N+1)) (v : Fin (r+1)) :
    let a' := h.trans (Scheme.Hom.preimage_mono l a)
    let b' := h.trans (Scheme.Hom.preimage_mono l b)
    ∑ t, (l.appLE _ A b').hom (Q.c.σ
        (Pfaffian.pair (toFields d.equations i) (Tangent.d (π₁ d.equations) (Q.w j))
          (Q.c.directions t))) *
      ((Q.c.seedFrame l).basis A b').repr ((P.c.seedFrame l).basis A a' v) t =
    (l.appLE B A h).hom (Q.frame.coord b ((M d.e).res a P.generator)) *
      (l.appLE _ A a').hom (P.c.σ
        (Pfaffian.pair (toFields d.equations i) (Tangent.d (π₁ d.equations) (P.w j))
          (P.c.directions v))) := by
  simp only [Coordinates.pair_slope]
  exact P.jacobian_change Q a b l h j v

#check @Cone.Data.Chart.seed_change
#check @EtaleChart.Coordinates.pair_u
#check @Cone.Data.Chart.jacobian_change
#print axioms direction_change_checked
#print axioms BundleFrame.unit_change
#print axioms BundleFrame.rebase
#print axioms BundleFrame.rebase_apply
#print axioms BundleFrame.pullFrame
#print axioms BundleFrame.pullFrame_basis
#print axioms BundleFrame.rebase_pull
#print axioms EtaleChart.Coordinates.evaluateDual
#print axioms EtaleChart.Coordinates.dual_value
#print axioms EtaleChart.Coordinates.directions
#print axioms EtaleChart.Coordinates.direction_value
#print axioms EtaleChart.Coordinates.pair_slope
#print axioms EtaleChart.Coordinates.pair_u
#print axioms EtaleChart.Coordinates.probe
#print axioms EtaleChart.Coordinates.probe_value
#print axioms EtaleChart.Coordinates.probe_res
#print axioms EtaleChart.Coordinates.probe_mul
#print axioms EtaleChart.Coordinates.seedFrame
#print axioms EtaleChart.Coordinates.seedFrame_apply
#print axioms EtaleChart.Coordinates.frame_slope
#print axioms EtaleChart.Coordinates.directionChange
#print axioms EtaleChart.Coordinates.sum_probe
#print axioms EtaleChart.Coordinates.slope_transition
#print axioms Cone.Data.Chart.ratio
#print axioms Cone.Data.Chart.ratio_eq
#print axioms Cone.Data.Chart.ratio_self
#print axioms Cone.Data.Chart.ratio_mul
#print axioms Cone.Data.Chart.ratio_unit
#print axioms Cone.Data.Chart.ratio_res
#print axioms Cone.Data.Chart.generator_pull
#print axioms Cone.Data.Chart.w_coordinates
#print axioms Cone.Data.Chart.w_change
#print axioms Cone.Data.Chart.parameter_section
#print axioms Cone.Data.Chart.common
#print axioms Cone.Data.Chart.common_seed
#print axioms Cone.Data.Chart.seed_res
#print axioms Cone.Data.Chart.seed_change
#print axioms Cone.Data.Chart.base_constant
#print axioms Cone.Data.Chart.jacobian_change

end
end RationalCurves
