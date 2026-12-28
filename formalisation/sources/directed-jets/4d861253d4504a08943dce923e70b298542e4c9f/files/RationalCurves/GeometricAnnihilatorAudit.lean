import RationalCurves.ConeVelocities

/-! Expanded audit of the relative tangent criterion over a chart with
nonvanishing coordinate. No assumption that a system of equations spans
the annihilator on the cone or cuts out its distribution is used. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MvPolynomial Opposite
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {K : Type u} [Field K] {N d : ℕ} {X W Y : Scheme.{u}}
  {s : X ⟶ Projective.base K} {j : X ⟶ ProjectiveSpace N K} {hj : j ≫ Projective.proj K N = s}
  {V : X.Modules} {i : V ⟶ dualSheaf (Omega s)}
  {A : (ProjectiveSpace N K).Opens} {B : W.Opens} {U : X.Opens} {l : Fin (N+1)}
  {t : Y ⟶ Projective.base K} (p : W ⟶ Limits.pullback t s)
  [Smooth t] [Smooth s] [Smooth p] [V.IsCoherent] [Mono i] [IsClosedImmersion j]
  (D : Projective.BoundedSystem s j hj i)

theorem common_kernel_checked (ha : IsAffineOpen A) (hl : A ≤ Projective.D K l)
    (hb : IsAffineOpen B) (a : B ≤ (p ≫ Limits.pullback.snd t s) ⁻¹ᵁ (j ⁻¹ᵁ A))
    (C : Pfaffian.SplitFrame i U d) (hU : j ⁻¹ᵁ A ≤ U)
    (z : Γ(dualSheaf (Omega (p ≫ Limits.pullback.fst t s)),B))
    (w : Fin (N+1) → Γ(W,B)) (unit : IsUnit (w l))
    (hw : ∀ b, w b = w l * (((p ≫ Limits.pullback.snd t s) ≫ j).appLE A B a).hom
      ((ProjectiveSpace N K).presheaf.map (homOfLE hl).op (Projective.ratio K l b))) :
    let b := p ≫ Limits.pullback.snd t s
    let d₁ := Omega.universalDerivation (p ≫ Limits.pullback.fst t s)
    let c := (((b ≫ j).appLE A B a).hom.comp (restriction hl)).comp (Projective.scalarOn K l)
    (∃ u, (Limits.pullback.fst (Tangent.dRel t s p)
        ((Scheme.Modules.pullback b).map i)).app B u = z) ↔
      ∀ m : Fin D.count, ∑ r : Fin (N+1),
        eval₂Hom c w ((D.polynomial m).coeff r) *
          dualPair z le_rfl (d₁.d (X := op B) (w r)) = 0 :=
  D.homogeneous_criterion p ha hl hb a C hU z w unit hw

#check @common_kernel_checked
#check @Projective.BoundedSystem.normalized_criterion
#check @Tangent.directional
#check @EulerForm.leibniz
#print axioms EulerForm.homogeneous_over
#print axioms EulerForm.value
#print axioms EulerForm.value_radial
#print axioms EulerForm.leibniz
#print axioms EulerForm.normalized_iff
#print axioms Projective.scalarOn
#print axioms Projective.eval_at_variables
#print axioms Projective.eval_divided
#print axioms Projective.pull_divided
#print axioms Projective.ambientValue
#print axioms Projective.BoundedSystem.field_on_chart
#print axioms Projective.velocity
#print axioms Projective.velocity_mul
#print axioms Projective.value_diff
#print axioms Projective.coordRing
#print axioms Projective.normalized_value
#print axioms Projective.BoundedSystem.normalized_criterion
#print axioms Projective.BoundedSystem.homogeneous_criterion
#print axioms Tangent.old_on
#print axioms Tangent.along
#print axioms Tangent.along_map
#print axioms Tangent.pull_map
#print axioms Tangent.theta_value
#print axioms Tangent.dualPull_unit
#print axioms Tangent.dualPull_pair
#print axioms Tangent.affine_ext
#print axioms Tangent.pull_res
#print axioms Tangent.dual_ext_on_pull
#print axioms Tangent.test
#print axioms Tangent.evaluate
#print axioms Tangent.test_along
#print axioms Tangent.evaluation_ext
#print axioms Tangent.productForms_along
#print axioms Tangent.squareForms_d
#print axioms Tangent.differential_d
#print axioms Tangent.directional
#print axioms Tangent.test_basis
#print axioms Tangent.test_of_image
#print axioms Tangent.reconstruct
#print axioms Tangent.test_reconstruct
#print axioms Tangent.field_iff
#print axioms Tangent.section_of_lift
#print axioms common_kernel_checked

end
end RationalCurves
