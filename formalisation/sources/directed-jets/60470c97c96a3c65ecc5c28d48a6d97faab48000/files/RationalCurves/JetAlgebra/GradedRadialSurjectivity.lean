import RationalCurves.JetAlgebra.GlobalRadialWeightKernel
import Mathlib.RingTheory.GradedAlgebra.RingHom

/-! Homogeneous preimages under the actual radial evaluation. The component
step uses the canonical graded decomposition, not an assumed homogeneous lift. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem gradedComponent_preimage {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (φ : 𝒜 →+*ᵍ ℬ) (hφ : Function.Surjective φ)
    (m : ℕ) (y : B) (hy : y ∈ ℬ m) : ∃ x : A, x ∈ 𝒜 m ∧ φ x = y := by
  obtain ⟨x,hx⟩ := hφ y
  refine ⟨DirectSum.decompose 𝒜 x m, (DirectSum.decompose 𝒜 x m).property,?_⟩
  exact (GradedRingHom.map_directSumDecompose 𝒜 ℬ φ).trans
    ((congrArg (fun z : B => (DirectSum.decompose ℬ z m : B)) hx).trans
      (DirectSum.decompose_of_mem_same ℬ hy))

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b : ℕ) (hbk : b ≤ k) (j : Fin ((fullJetData X).N+1)) (u : Γ(C.toScheme,V.1))
  (hu : u * fullCurveSeedValues X C f U V hf ha j = 1)

include hf ha hbk hu in
theorem fullRadialJetEval_homogeneous_preimage (m : ℕ) (p : MvPolynomial (Fin b) Γ(C.toScheme,V.1))
    (hp : p.IsWeightedHomogeneous (fun q : Fin b => q.val+1) m) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    ∃ z : BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) V.1) k,
      z ∈ BasedJetAlgebra.grading (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k m ∧
      fullRadialJetEval X C f V k b z = p := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let ε := relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1
  let w := fun q : Fin b => q.val+1
  letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule Γ(C.toScheme,V.1) w) :=
    MvPolynomial.weightedGradedAlgebra (R := Γ(C.toScheme,V.1)) (w := w)
  let F : BasedJetAlgebra.grading ε k →+*ᵍ
      MvPolynomial.weightedHomogeneousSubmodule Γ(C.toScheme,V.1) w :=
    { (fullRadialJetEval X C f V k b).toRingHom with
      map_mem := fun {m} {z} hz => fullRadialJetEval_frame_homogeneous X C f U V hf ha k b m z hz }
  exact gradedComponent_preimage (BasedJetAlgebra.grading ε k)
    (MvPolynomial.weightedHomogeneousSubmodule Γ(C.toScheme,V.1) w) F
    (fullRadialJetEval_surjective X C f U V hf ha k b hbk j u hu) m p hp

include hf ha hbk hu in
theorem fullRadialWeightSection_preimage (m : ℕ) (p : MvPolynomial (Fin b) Γ(C.toScheme,V.1))
    (hp : p.IsWeightedHomogeneous (fun q : Fin b => q.val+1) m) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    ∃ x : Γ((fullJetAlgebra X C f k).part m,V.1),
      fullRadialJetEval X C f V k b
        (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
          (fullConeSection_over X C f) k V m x) = p := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  obtain ⟨z,hz,hQ⟩ := fullRadialJetEval_homogeneous_preimage X C f U V hf ha k b hbk j u hu m p hp
  obtain ⟨x,hx⟩ := jetLinearPiece.exists_jetSection_eq (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V m z hz
  exact ⟨x,(congrArg (fullRadialJetEval X C f V k b) hx).trans hQ⟩

end
end RationalCurves.JetAlgebra
