import RationalCurves.SeedChartTest

/-! Expand the form test all the way to sums over homogeneous
coordinates and derivatives of the actual polynomial representatives. -/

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
  [V.IsCoherent] [Mono i] {d : Data i} {r n : ℕ}

theorem congruence_checked (P : d.Chart n r) {R : Type v} [CommRing R]
    {k : ℕ} (α : Γ(X,P.c.base) →+* R)
    (f : Γ(punctured d.equations,P.c.domain) →+* Trunc R (k+1)) :
    (((∀ x, f (P.c.φ x) = reduce (k+1) (Polynomial.C (α x))) ∧
        ∀ x, atZero k (f x) = α (P.c.σ x)) ∧
      ∃ z : Γ(Omega (π₁ d.equations),P.c.domain) →ₛₗ[lower f] Trunc R k,
        (∀ x, z (Tangent.d (π₁ d.equations) x) =
          reduce k (Polynomial.derivative (rep (f x)))) ∧
        ∃ v : Fin (r+1) → Trunc R k, ∀ ω, z ω =
          ∑ a, lower f (dualPair ((toFields d.equations i).app P.c.domain
            (P.c.vectors.fields.basis P.c.domain le_rfl a)) le_rfl ω) * v a) ↔
    ((∀ x, f (P.c.φ x) = reduce (k+1) (Polynomial.C (α x))) ∧
      ∀ x, atZero k (f x) = α (P.c.σ x)) ∧
      ∀ j, ∑ b, MvPolynomial.eval₂Hom ((lower f).comp P.scalar)
        (fun a => cut (Nat.le_succ k) (f (P.w a))) ((d.system.polynomial j).coeff b) *
        reduce k (Polynomial.derivative (rep (f (P.w b)))) = 0 :=
  P.pfaffian α f

#check @Cone.Data.cover
#check @Cone.Data.Chart.velocities
#print axioms congruence_checked
#print axioms Transport.excess
#print axioms Transport.excess_pull
#print axioms Transport.transfer
#print axioms Pfaffian.SplitFrame.residual
#print axioms Pfaffian.SplitFrame.residual_eq
#print axioms Pfaffian.SplitFrame.residual_zero
#print axioms Pfaffian.SplitFrame.residual_fixed
#print axioms Pfaffian.at_self
#print axioms EtaleChart.Coordinates.kills
#print axioms Tangent.onForms
#print axioms Tangent.onForms_d
#print axioms Tangent.evaluate_rel
#print axioms Tangent.lift_coordinate
#print axioms BundleFrame.realize
#print axioms Tangent.field_test
#print axioms Tangent.directed_test
#print axioms Projective.formPull
#print axioms Projective.formPull_diff
#print axioms Projective.BoundedSystem.test_forms
#print axioms Projective.formPull_value
#print axioms Projective.BoundedSystem.test_normal
#print axioms EulerForm.relative_scale
#print axioms Projective.BoundedSystem.test_coordinates
#print axioms Cone.Data.cover
#print axioms Cone.Data.Chart.fst
#print axioms Cone.Data.Chart.generatorOn
#print axioms Cone.Data.Chart.trivialize
#print axioms Cone.Data.Chart.w
#print axioms Cone.Data.Chart.scalar
#print axioms Cone.Data.Chart.unit
#print axioms Cone.Data.Chart.velocities
#print axioms Cone.Data.Chart.pfaffian
#print axioms Cone.Data.Chart.mk

end
end RationalCurves
