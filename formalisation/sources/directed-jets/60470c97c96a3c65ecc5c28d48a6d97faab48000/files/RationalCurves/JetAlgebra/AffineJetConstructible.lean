import RationalCurves.JetAlgebra.ActualNonradialDensity
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.FinitePresentation

/-! Chevalley's theorem for the actual affine jet algebra. Its explicit
finite polynomial coordinate surjection supplies finite type, and the
actual affine curve ring is Noetherian. The high/radial ideals are actual
finite spans, so the nonradial locus and its base image are constructible. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Topology
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

include hf ha in
theorem fullAffineJet_finitePresentation (k : ℕ) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    Algebra.FinitePresentation Γ(C.toScheme,V.1) (BasedJetAlgebra
      (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI : IsNoetherianRing Γ(C.toScheme,V.1) := IsLocallyNoetherian.component_noetherian V
  apply Algebra.FinitePresentation.of_finiteType.mp
  exact Algebra.FiniteType.of_surjective (fullBasedJetCoordinateEval X C f k U V hf ha)
    (fullBasedJetCoordinateEval_surjective X C f k U V hf ha)

theorem fullAffineNonradialImage_constructible (k b : ℕ) :
    IsConstructible (fullAffineNonradialImage X C f U V hf ha k b) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let I := fullAffineHighIdeal X C f U V hf ha k b
  let J := fullAffineRadialIdeal X C f U V hf ha k b
  have hI : I.FG := Submodule.fg_span (Set.finite_range _)
  have hJ : J.FG := Submodule.fg_span (Set.finite_range _)
  dsimp only [fullAffineNonradialImage]
  apply PrimeSpectrum.isConstructible_comap_image
    (RingHom.finitePresentation_algebraMap.mpr (fullAffineJet_finitePresentation X C f U V hf ha k))
  apply IsConstructible.sdiff
  · rw [← isConstructible_compl]
    exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg hI).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  · rw [← isConstructible_compl]
    exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg hJ).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

end
end RationalCurves.JetAlgebra
