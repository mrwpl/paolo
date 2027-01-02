import RationalCurves.JetAlgebra.RadialCoordinateRead
import RationalCurves.JetAlgebra.TransportRadialQuotient

/-! The actual affine based-jet radial quotient on the chosen cone.
Its substitution is constructed geometrically and compared on the actual
coordinate generators. A unit seed entry is an explicit local-chart condition;
global gluing and the global ideal/power dictionary remain separate. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Jets
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b : ℕ)

def fullCurveSeedValues (j : Fin ((fullJetData X).N+1)) : Γ(C.toScheme,V.1) :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  relativeJetScheme.augmentation (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) V.1 (fullCurveFrameFunctions X C f U V hf ha j)

theorem fullRadialJetEval_frameCoeff (q : Fin k) (j : Fin ((fullJetData X).N+1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    fullRadialJetEval X C f V k b
      (coefficientGenerators (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
        (fullCurveFrameFunctions X C f U V hf ha) (q,j)) =
      if h : q.val < b then MvPolynomial.C (fullCurveSeedValues X C f U V hf ha j) *
        MvPolynomial.X ⟨q.val,h⟩ else 0 := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  rw [coefficientGenerators,
    fullRadialJetEval_coeffClass X C f V k b (q.val+1) (Nat.succ_le_iff.mpr q.isLt),
    basedCoeff_eq_term, fullRadialRead_frame X C f U V hf ha k b j]
  change term _ q.succ = _
  dsimp only [constants, RingHom.comp_apply]
  rw [term_const_mul, radialScalar_block]
  by_cases h : q.val < b
  · simp only [dif_pos h, fullCurveSeedValues]
  · simp only [dif_neg h, mul_zero]

theorem fullBasedJetCoordinateEval_radial :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (fullRadialJetEval X C f V k b).toRingHom.comp
      (fullBasedJetCoordinateEval X C f k U V hf ha).toRingHom =
      radialEval k b (fullCurveSeedValues X C f U V hf ha) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let P := fullBasedJetCoordinateEval X C f k U V hf ha
  let Q := fullRadialJetEval X C f V k b
  change Q.toRingHom.comp P.toRingHom = _
  apply MvPolynomial.ringHom_ext
  · intro r
    change Q (P (MvPolynomial.C r)) = radialEval k b (fullCurveSeedValues X C f U V hf ha) (MvPolynomial.C r)
    rw [radialEval, MvPolynomial.eval₂Hom_C]
    change Q (P (algebraMap Γ(C.toScheme,V.1)
      (MvPolynomial (Fin k × Fin ((fullJetData X).N+1)) Γ(C.toScheme,V.1)) r)) =
      algebraMap Γ(C.toScheme,V.1) (MvPolynomial (Fin b) Γ(C.toScheme,V.1)) r
    exact (congrArg Q (P.commutes r)).trans (Q.commutes r)
  · rintro ⟨q,j⟩
    change Q (P (MvPolynomial.X (q,j))) = radialEval k b (fullCurveSeedValues X C f U V hf ha) (MvPolynomial.X (q,j))
    dsimp only [P, fullBasedJetCoordinateEval]
    rw [MvPolynomial.aeval_X]
    simpa only [Q, radialEval, MvPolynomial.eval₂Hom_X'] using
      fullRadialJetEval_frameCoeff X C f U V hf ha k b q j

variable (hbk : b ≤ k) (j0 : Fin ((fullJetData X).N+1)) (u : Γ(C.toScheme,V.1))
  (hu : u * fullCurveSeedValues X C f U V hf ha j0 = 1)

include hbk hu in
theorem fullRadialJetEval_surjective :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    Function.Surjective (fullRadialJetEval X C f V k b) :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  mapped_radial_surjective _ _ _ (fullBasedJetCoordinateEval_radial X C f U V hf ha k b) hbk j0 u hu

include hbk hu in
theorem fullRadialJetEval_kernel :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    RingHom.ker (fullRadialJetEval X C f V k b).toRingHom =
      (highIdeal (R := Γ(C.toScheme,V.1)) (ι := Fin ((fullJetData X).N+1)) k b).map
          (fullBasedJetCoordinateEval X C f k U V hf ha).toRingHom ⊔
        (radialIdeal k b (fullCurveSeedValues X C f U V hf ha)).map
          (fullBasedJetCoordinateEval X C f k U V hf ha).toRingHom :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  mapped_radial_kernel _ _ _ (fullBasedJetCoordinateEval_radial X C f U V hf ha k b)
    (fullBasedJetCoordinateEval_surjective X C f k U V hf ha) hbk j0 u hu

def fullBasedJetRadialQuotient :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) V.1) k ⧸
        ((highIdeal (R := Γ(C.toScheme,V.1)) (ι := Fin ((fullJetData X).N+1)) k b).map
            (fullBasedJetCoordinateEval X C f k U V hf ha).toRingHom ⊔
          (radialIdeal k b (fullCurveSeedValues X C f U V hf ha)).map
            (fullBasedJetCoordinateEval X C f k U V hf ha).toRingHom)) ≃ₐ[Γ(C.toScheme,V.1)]
      MvPolynomial (Fin b) Γ(C.toScheme,V.1) :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  mappedRadialQuotient _ _ _ (fullBasedJetCoordinateEval_radial X C f U V hf ha k b)
    (fullBasedJetCoordinateEval_surjective X C f k U V hf ha) hbk j0 u hu

theorem fullBasedJetRadialQuotient_mk
    (x : letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
      BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    fullBasedJetRadialQuotient X C f U V hf ha k b hbk j0 u hu (Ideal.Quotient.mk _ x) =
      fullRadialJetEval X C f V k b x := rfl

end
end RationalCurves.JetAlgebra
