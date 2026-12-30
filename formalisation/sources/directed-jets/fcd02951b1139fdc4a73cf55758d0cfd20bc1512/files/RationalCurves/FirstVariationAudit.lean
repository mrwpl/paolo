import RationalCurves.FirstVariation

/-! First variation, with independent ascriptions of the coefficient
and ordinary-degree clauses for all regular chart functions. -/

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

theorem variation_checked {d : Data i} {n : ℕ} [SmoothOfRelativeDimension n (overField K X)]
    (P : d.Chart n r) (hc : CharZero K ∨ IsIso i) {x : X} (hx : x ∈ P.c.base)
    (k : ℕ) (f : Γ(punctured d.equations,P.c.domain) →+*
      Trunc (MvPolynomial (Fin k × Fin (r+1)) Γ(X,P.c.base)) (k+1))
    (hf : P.c.Universal f)
    (q : Fin k) (v : Γ(punctured d.equations,P.c.domain)) :
    ∃ Φ : MvPolynomial (Fin k × Fin (r+1)) Γ(X,P.c.base),
      (rep (f v)).coeff (q.val+1) = (∑ a : Fin (r+1),
        C (P.c.σ (P.c.restrictedBasis.repr
          (restrictDirections P.c.vectors (Tangent.d (π₁ d.equations) v)) a)) *
          MvPolynomial.X (q,a)) + Φ ∧
      (∀ b ∈ Φ.support, (∑ j, (j.1.val + 1) * b j) = q.val+1) ∧
      ∀ b ∈ Φ.support, 2 ≤ b.degree := by
  obtain ⟨Φ,h,hp,hd⟩ := P.expansion hc hx hf q v
  rw [term_rep] at h
  refine ⟨Φ,h,fun b hb => ?_,hd⟩
  simpa only [Finsupp.weight_eq_sum,smul_eq_mul,wt,mul_comm] using hp (mem_support_iff.mp hb)

theorem transverse_checked {d : Data i} {n : ℕ} (P : d.Chart n r) [CharZero K]
    (k : ℕ) (f : Γ(punctured d.equations,P.c.domain) →+*
      Trunc (MvPolynomial (Fin k × Fin (r+1)) Γ(X,P.c.base)) (k+1))
    (hf : P.c.Universal f) (q : Fin k) (a : Fin (r+1)) (j : P.c.Transverse) :
    coeff (Finsupp.single (q,a) 1) ((rep (f (P.c.center j.val))).coeff (q.val+1)) =
      P.c.σ (P.c.L j a) := by
  have h := P.c.variation_transverse (seed_left d.equations) hf q a
    (fun l _ => units_of_characteristic_zero (K := K) P.c.base l) j
  rw [term_rep,linearAt_eq] at h
  exact h

#check @EtaleChart.Coordinates.linear_directed
#check @Cone.Data.Chart.taylor_linear
#check @Cone.Data.Chart.expansion
#print axioms variation_checked
#print axioms transverse_checked
#print axioms Jets.linearAt
#print axioms Jets.linearAt_eq
#print axioms Jets.pderiv_value
#print axioms Jets.linearAt_mul
#print axioms Jets.linearAt_C
#print axioms Jets.linearAt_X
#print axioms Jets.linearAt_weight
#print axioms Jets.const_weight
#print axioms Jets.term_cut
#print axioms Jets.term_speed
#print axioms Jets.term_add
#print axioms Jets.term_sum
#print axioms Jets.Specializes
#print axioms Jets.Specializes.cut
#print axioms Jets.Specializes.speed
#print axioms Jets.linear_product
#print axioms Jets.differential_exists
#print axioms Jets.linear_speed
#print axioms Jets.linear_graph
#print axioms EtaleChart.Coordinates.specializes
#print axioms EtaleChart.Coordinates.linear_free
#print axioms EtaleChart.Coordinates.linear_differential
#print axioms EtaleChart.Coordinates.linear_directed
#print axioms EtaleChart.Coordinates.slope
#print axioms EtaleChart.Coordinates.slope_u
#print axioms EtaleChart.Coordinates.slope_w
#print axioms EtaleChart.Coordinates.variation
#print axioms EtaleChart.Coordinates.variation_transverse
#print axioms Jets.higher_order
#print axioms Jets.firstForm
#print axioms Jets.first_weight
#print axioms Jets.first_linear
#print axioms Jets.remainder_order
#print axioms Cone.Data.Chart.jacobian
#print axioms Cone.Data.Chart.allowed
#print axioms Cone.Data.Chart.taylor_linear
#print axioms Cone.Data.Chart.expansion

end
end RationalCurves
