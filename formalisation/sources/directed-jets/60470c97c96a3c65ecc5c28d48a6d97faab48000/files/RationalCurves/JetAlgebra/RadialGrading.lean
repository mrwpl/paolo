import RationalCurves.JetAlgebra.CoefficientGrading

/-! The actual radial evaluation preserves the manuscript's weights on
frame charts. Its gradedness is derived from actual coordinate generation. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MvPolynomial
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b : ℕ)

theorem fullRadialJetEval_generator_homogeneous (j : Fin ((fullJetData X).N+1))
    (n : ℕ) (hn : n ≤ k) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (fullRadialJetEval X C f V k b
      (BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k n
        (fullCurveFrameFunctions X C f U V hf ha j))).IsWeightedHomogeneous
      (fun q : Fin b => q.val+1) n := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  cases n with
  | zero =>
    rw [BasedJetAlgebra.coeffClass_zero_order]
    change (fullRadialJetEval X C f V k b (algebraMap Γ(C.toScheme,V.1) _ _)).IsWeightedHomogeneous _ 0
    rw [AlgHom.commutes]
    exact isWeightedHomogeneous_C _ _
  | succ n =>
    let q : Fin k := ⟨n,Nat.lt_of_succ_le hn⟩
    change (fullRadialJetEval X C f V k b
      (coefficientGenerators (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
        (fullCurveFrameFunctions X C f U V hf ha) (q,j))).IsWeightedHomogeneous _ (n+1)
    rw [fullRadialJetEval_frameCoeff]
    by_cases h : q.val < b
    · rw [dif_pos h]
      have he := (isWeightedHomogeneous_C (fun q : Fin b => q.val+1)
        (fullCurveSeedValues X C f U V hf ha j)).mul
        (isWeightedHomogeneous_X Γ(C.toScheme,V.1) (fun q : Fin b => q.val+1) ⟨q.val,h⟩)
      simpa only [zero_add] using he
    · rw [dif_neg h]
      exact isWeightedHomogeneous_zero Γ(C.toScheme,V.1) _ _

include hf ha in
theorem fullRadialJetEval_coefficient_homogeneous
    (x : Γ((fullTwistedCone X C f).left,(fullTwistedCone X C f).hom ⁻¹ᵁ V.1)) (n : ℕ) (hn : n ≤ k) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (fullRadialJetEval X C f V k b
      (BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k n x)).IsWeightedHomogeneous
      (fun q : Fin b => q.val+1) n := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  apply coefficient_image_homogeneous_of_generators _ k
    (fullCurveFrameFunctions X C f U V hf ha) (fun q : Fin b => q.val+1)
    (fullRadialJetEval X C f V k b)
    (fullRadialJetEval_generator_homogeneous X C f U V hf ha k b)
    (x := x) _ n hn
  rw [fullCurveFrameFunctions_adjoin_relative X C f U V hf ha]
  trivial

include hf ha in
theorem fullRadialJetEval_frame_homogeneous
    (m : ℕ)
    (x : letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
      BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k)
    (hx : letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
      x ∈ BasedJetAlgebra.grading (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k m) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (fullRadialJetEval X C f V k b x).IsWeightedHomogeneous (fun q : Fin b => q.val+1) m := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  exact basedJet_map_homogeneous _ k (fun q : Fin b => q.val+1) (fullRadialJetEval X C f V k b)
    (fun n hn x => fullRadialJetEval_coefficient_homogeneous X C f U V hf ha k b x n hn) hx

end
end RationalCurves.JetAlgebra
