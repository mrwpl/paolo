import RationalCurves.JetAlgebra.ActualNonradialCharacter
import RationalCurves.JetAlgebra.CharacterPolynomial

/-! Reify the actual affine cone-coordinate functions under an actual
jet character. The constant coefficients are the actual seed values;
annihilation of the actual high ideal gives polynomial degree at most b. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k : ℕ) (β : fullAffineJetRing X C f V k →+* K)

theorem fullHighFrameGenerator_coeffClass (b : ℕ) (i : highLabels X k b) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    fullHighFrameGenerator X C f U V hf ha k b i =
      BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k (i.1.1.val+1)
          (fullCurveFrameFunctions X C f U V hf ha i.1.2) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  have he := fullBasedJetCoordinateEval_X X C f k U V hf ha i.1.1 i.1.2
  simpa only [fullHighFrameGenerator,fullHighFamily,fullCurveDualFrame,
    fullBasedJetCoordinateEval,MvPolynomial.aeval_X,coefficientGenerators] using he.symm

def fullCharacterPolynomial (j : Fin ((fullJetData X).N+1)) : Polynomial K :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  characterPolynomial (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k β
      (fullCurveFrameFunctions X C f U V hf ha j)

theorem fullCharacterPolynomial_coeff (j : Fin ((fullJetData X).N+1)) (n : ℕ) (hn : n ≤ k) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (fullCharacterPolynomial X C f U V hf ha k β j).coeff n =
      β (BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k n
          (fullCurveFrameFunctions X C f U V hf ha j)) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  exact characterPolynomial_coeff _ k β _ n hn

theorem fullCharacterPolynomial_constant (j : Fin ((fullJetData X).N+1)) :
    (fullCharacterPolynomial X C f U V hf ha k β j).coeff 0 =
      (β.comp (fullAffineJetBaseMap X C f V k)) (fullCurveSeedValues X C f U V hf ha j) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  dsimp only [fullCharacterPolynomial]
  rw [characterPolynomial_constant]
  rfl

theorem fullCharacterPolynomial_cutoff (b : ℕ)
    (hI : fullAffineHighIdeal X C f U V hf ha k b ≤ RingHom.ker β)
    (j : Fin ((fullJetData X).N+1)) :
    (fullCharacterPolynomial X C f U V hf ha k β j).natDegree ≤ b := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  dsimp only [fullCharacterPolynomial]
  apply characterPolynomial_cutoff
  intro n hbn hnk
  let q : Fin k := ⟨n-1,by omega⟩
  let i : highLabels X k b := ⟨(q,j),by dsimp only [q]; omega⟩
  have he : q.val+1 = n := by dsimp only [q]; omega
  have hz := hI (Ideal.subset_span (Set.mem_range_self i))
  change β (fullHighFrameGenerator X C f U V hf ha k b i) = 0 at hz
  rw [fullHighFrameGenerator_coeffClass] at hz
  change β (BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k (q.val+1)
      (fullCurveFrameFunctions X C f U V hf ha j)) = 0 at hz
  rwa [he] at hz

end
end RationalCurves.JetAlgebra
