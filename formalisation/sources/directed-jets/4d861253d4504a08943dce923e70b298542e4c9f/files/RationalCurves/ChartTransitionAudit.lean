import RationalCurves.DeterminantFactor

/-! The nonlinear changes, expressed in the actual pulled bases with
their coefficients and no auxiliary triangularity assumption. -/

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

variable {d : Cone.Data i} {k n : ℕ} [NeZero k]
  [SmoothOfRelativeDimension n (overField K X)] (hc : CharZero K ∨ IsIso i)
  (P Q : d.Param n r k) {Y : Scheme.{u}} (l : Y ⟶ X)
  {A : Y.Opens} (a : A ≤ l ⁻¹ᵁ P.patch.c.base) (b : A ≤ l ⁻¹ᵁ Q.patch.c.base)

include hc in
theorem nonlinear_checked (q : Fin k) (j : Fin (r+1)) :
    ∃ Φ : MvPolynomial (Fin k × Fin (r+1)) Γ(Y,A),
      P.change Q l a b (MvPolynomial.X (q,j)) =
        (∑ t, C (((Q.patch.c.seedFrame l).basis A b).repr
          ((P.patch.c.seedFrame l).basis A a t) j) * MvPolynomial.X (q,t)) + Φ ∧
      IsWeightedHomogeneous (fun x : Fin k × Fin (r+1) => x.1.val+1) Φ (q.val+1) ∧
      (∀ d ∈ Φ.support, 2 ≤ d.degree) ∧
      ∀ d ∈ Φ.support, ∀ x, 0 < d x → x.1.val < q.val := by
  obtain ⟨Φ,e⟩ := P.nonlinear Q l a b hc
  refine ⟨Φ.term (q,j),?_,Φ.weight _,Φ.order _,fun d hd x hx => ?_⟩
  · rw [e,aeval_X]
    rfl
  · exact Nat.succ_lt_succ_iff.mp (Weights.earlier _ Φ (q,j) d hd x hx)

include hc in
theorem nonlinear_det_checked (m : ℕ) :
    LinearMap.det (P.onWeight Q l a b m) =
    (((Q.patch.c.seedFrame l).basis A b).toMatrix ((P.patch.c.seedFrame l).basis A a)).det ^
      (Weights.jet k).exponent (r+1) m :=
  P.factor_det Q l a b m hc

#check @Cone.Data.Param.change_spec
#check @Cone.Data.Param.change_comp
#check @Cone.Data.Param.nonlinear
#print axioms nonlinear_checked
#print axioms nonlinear_det_checked
#print axioms Jets.multiply
#print axioms Jets.multiply_zero
#print axioms Jets.multiply_block
#print axioms Jets.multiply_speed
#print axioms Jets.multiply_forms
#print axioms Jets.Family.test_transport
#print axioms Jets.Generates
#print axioms Jets.Generates.induct
#print axioms Jets.Generates.unique
#print axioms Jets.Transports
#print axioms Jets.Transports.unique
#print axioms Jets.extend_parameters
#print axioms Jets.transport_exists
#print axioms Jets.Transports.self
#print axioms Jets.Transports.comp
#print axioms Jets.Transports.naturality
#print axioms Jets.map_graded
#print axioms Jets.chart_block_weight
#print axioms Jets.Transports.graded
#print axioms Jets.linearAt_map
#print axioms Jets.origin_preserved
#print axioms Jets.linearAt_induct
#print axioms Jets.Transports.linear
#print axioms Jets.correction
#print axioms Cone.Data.Chart.factor
#print axioms Cone.Data.Chart.factor_on
#print axioms Cone.Data.Chart.factor_id
#print axioms Cone.Data.Chart.factor_mul
#print axioms Cone.Data.Chart.factor_res
#print axioms Cone.Data.Chart.toSmaller
#print axioms Cone.Data.Param.tuple
#print axioms Cone.Data.Param.generates
#print axioms Cone.Data.Param.graded
#print axioms Cone.Data.Param.coeffs
#print axioms Cone.Data.Param.scale
#print axioms Cone.Data.Param.seed_transport
#print axioms Cone.Data.Param.base_transport
#print axioms Cone.Data.Param.defined
#print axioms Cone.Data.Param.change
#print axioms Cone.Data.Param.change_spec
#print axioms Cone.Data.Param.change_graded
#print axioms Cone.Data.Param.change_id
#print axioms Cone.Data.Param.change_comp
#print axioms Cone.Data.Param.coeffs_res
#print axioms Cone.Data.Param.change_res
#print axioms Cone.Data.Param.matrix
#print axioms Cone.Data.Param.linear
#print axioms Cone.Data.Param.nonlinear
#print axioms Cone.Data.Param.onWeight
#print axioms Cone.Data.Param.onWeight_apply
#print axioms Cone.Data.Param.factor_det

end
end RationalCurves
