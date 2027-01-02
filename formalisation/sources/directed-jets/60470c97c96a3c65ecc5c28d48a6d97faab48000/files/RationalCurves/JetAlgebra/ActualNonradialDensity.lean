import RationalCurves.JetAlgebra.ActualGenericTail
import RationalCurves.JetAlgebra.CoefficientBoundFromTail
import RationalCurves.JetAlgebra.AnalyticClosure

/-! The actual nonradial affine jet locus is dense over its affine base,
once the manuscript's positive hyperplane degree and harmonic choice are
supplied. Its negation gives actual generic nilpotence, the torsion-sensitive
double-filtration bound and the convergent-series limit contradiction.
Constructing the rational image curve is still a separate obligation. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

def fullAffineNonradialImage (k b : ℕ) : Set (PrimeSpectrum Γ(C.toScheme,V.1)) :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  PrimeSpectrum.comap (algebraMap Γ(C.toScheme,V.1) (BasedJetAlgebra
    (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) V.1) k)) ''
      (PrimeSpectrum.zeroLocus (fullAffineHighIdeal X C f U V hf ha k b : Set _) \
        PrimeSpectrum.zeroLocus (fullAffineRadialIdeal X C f U V hf ha k b : Set _))

theorem fullAffineNonradialImage_dense [CharZero K] (δ b : ℕ) [NeZero (δ*b)]
    (hV : Nonempty V.1) (hδ : 0 < δ)
    (hA : 0 < (LineBundle.ofModules (fullCurveLine X C f)).degree)
    (hlarge : ((LineBundle.ofModules (fullCurveLine X C f)).degree : ℝ) *
      (fullJetDimension X+1) * δ <
        (VectorBundle.degree (fullConeVectorBundle X C f) : ℝ) * (harmonic (δ*b) : ℝ)) :
    closure (fullAffineNonradialImage X C f U V hf ha (δ*b) b) = Set.univ := by
  by_contra hn
  obtain ⟨M,hM,htail⟩ := fullDoubleFactor_rank_tail_of_nondense X C f U V hf ha (δ*b) b hV hn
  have hbk : b ≤ δ*b := by simpa using Nat.mul_le_mul_right b hδ
  apply no_filtration_bound X C f δ b
    ((LineBundle.ofModules (fullCurveLine X C f)).degree : ℝ) (M : ℝ)
  · exact_mod_cast hA
  · exact hδ
  · exact hlarge
  · intro m
    exact fullVector_coefficient_bound_of_rank_tail X C f (δ*b) b M m hbk hA.le
      (fun p i hi => htail p i m hi)

end
end RationalCurves.JetAlgebra
