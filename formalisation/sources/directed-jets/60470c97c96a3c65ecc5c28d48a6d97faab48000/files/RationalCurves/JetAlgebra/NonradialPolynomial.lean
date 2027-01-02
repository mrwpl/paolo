import RationalCurves.JetAlgebra.ActualCharacterPolynomial

/-! Actual radial nonvanishing gives nonradial coordinate polynomials.
The radial generators are precisely alternating seed/coefficient minors.
A surviving minor is a nonzero coefficient of the corresponding
polynomial cross product. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b : ℕ)

theorem fullRadialFrameGenerator_coeffClass (r : radialLabels X k b) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    fullRadialFrameGenerator X C f U V hf ha k b r =
      algebraMap Γ(C.toScheme,V.1) (fullAffineJetRing X C f V k)
        (fullCurveSeedValues X C f U V hf ha r.1.2.1) *
      BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k (r.1.1.val+1)
          (fullCurveFrameFunctions X C f U V hf ha r.1.2.2) -
      algebraMap Γ(C.toScheme,V.1) (fullAffineJetRing X C f V k)
        (fullCurveSeedValues X C f U V hf ha r.1.2.2) *
      BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k (r.1.1.val+1)
          (fullCurveFrameFunctions X C f U V hf ha r.1.2.1) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  have he := fullRadialMap_frame_chart X C f U V hf ha k r.1.1 r.1.2.1 r.1.2.2
  simpa only [fullRadialFrameGenerator,fullRadialFamily,fullCurveDualFrame,
    fullBasedJetCoordinateEval,map_sub,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
    coefficientGenerators] using he

theorem fullCharacterPolynomial_nonradial (β : fullAffineJetRing X C f V k →+* K)
    (hJ : ¬fullAffineRadialIdeal X C f U V hf ha k b ≤ RingHom.ker β) :
    ∃ i j : Fin ((fullJetData X).N+1),
      Polynomial.C ((β.comp (fullAffineJetBaseMap X C f V k))
        (fullCurveSeedValues X C f U V hf ha i)) * fullCharacterPolynomial X C f U V hf ha k β j ≠
      Polynomial.C ((β.comp (fullAffineJetBaseMap X C f V k))
        (fullCurveSeedValues X C f U V hf ha j)) * fullCharacterPolynomial X C f U V hf ha k β i := by
  classical
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  have hex : ∃ r : radialLabels X k b, β (fullRadialFrameGenerator X C f U V hf ha k b r) ≠ 0 := by
    by_contra! h
    apply hJ
    apply Ideal.span_le.mpr
    rintro x ⟨r,rfl⟩
    exact h r
  obtain ⟨r,hr⟩ := hex
  refine ⟨r.1.2.1,r.1.2.2,fun he => ?_⟩
  have hn : r.1.1.val+1 ≤ k := Nat.succ_le_of_lt r.1.1.2
  have hc := congrArg (fun p : Polynomial K => p.coeff (r.1.1.val+1)) he
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    fullCharacterPolynomial_coeff X C f U V hf ha k β r.1.2.2 _ hn,
    fullCharacterPolynomial_coeff X C f U V hf ha k β r.1.2.1 _ hn] at hc
  apply hr
  rw [fullRadialFrameGenerator_coeffClass,map_sub,map_mul,map_mul]
  exact sub_eq_zero.mpr hc

end
end RationalCurves.JetAlgebra
