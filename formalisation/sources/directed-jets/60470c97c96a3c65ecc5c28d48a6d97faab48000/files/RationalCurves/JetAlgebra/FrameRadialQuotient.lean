import RationalCurves.JetAlgebra.CoefficientSourceFrames

/-! The polynomial quotient for ideals read from the actual global generator
maps, and local surjectivity without a supplied unit-entry hypothesis. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b : ℕ) (hbk : b ≤ k) (j : Fin ((fullJetData X).N+1)) (u : Γ(C.toScheme,V.1))
  (hu : u * fullCurveSeedValues X C f U V hf ha j = 1)

def fullFrameRadialQuotient :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) V.1) k ⧸
      (fullAffineHighIdeal X C f U V hf ha k b ⊔ fullAffineRadialIdeal X C f U V hf ha k b)) ≃ₐ[Γ(C.toScheme,V.1)]
        MvPolynomial (Fin b) Γ(C.toScheme,V.1) :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  { (Ideal.quotEquivOfEq (fullAffineHighRadial_kernel X C f U V hf ha k b hbk j u hu).symm).trans
      ((fullRadialJetEval X C f V k b).toRingHom.quotientKerEquivOfSurjective
        (fullRadialJetEval_surjective X C f U V hf ha k b hbk j u hu)) with
    commutes' r := by
      change fullRadialJetEval X C f V k b (algebraMap Γ(C.toScheme,V.1) _ r) = _
      exact (fullRadialJetEval X C f V k b).commutes r }

theorem fullFrameRadialQuotient_mk
    (x : letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
      BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    fullFrameRadialQuotient X C f U V hf ha k b hbk j u hu (Ideal.Quotient.mk _ x) =
      fullRadialJetEval X C f V k b x := rfl

theorem fullRadialJetEval_locally_surjective (c : C.toScheme) (k b : ℕ) (hbk : b ≤ k) :
    ∃ V : C.toScheme.affineOpens, c ∈ V.1 ∧
      (letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
       Function.Surjective (fullRadialJetEval X C f V k b)) := by
  obtain ⟨U,V,hf,hc,a,ha,j,hj⟩ := fullSeed_unit_charts X C f c
  refine ⟨V,hc,?_⟩
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  exact fullRadialJetEval_surjective X C f U V hf ha k b hbk j 1 (by rw [hj,one_mul])

end
end RationalCurves.JetAlgebra
