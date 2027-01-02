import RationalCurves.JetAlgebra.RadialReadRestriction
import MiyaokaMori.Paper.S2WeightedJets.Jets.JetAlgebraLocalization

/-! Restriction naturality of the actual radial algebra evaluation. -/

open CategoryTheory AlgebraicGeometry RationalCurves.Jets
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem basedJet_ringHom_ext {R B S : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing S] (ε : B →ₐ[R] R) (k : ℕ) (ψ χ : BasedJetAlgebra ε k →+* S)
    (hC : ∀ r, ψ (algebraMap R _ r) = χ (algebraMap R _ r))
    (hX : ∀ (q : Fin k) (b : B), ψ (BasedJetAlgebra.coeffClass ε k (q.val+1) b) =
      χ (BasedJetAlgebra.coeffClass ε k (q.val+1) b)) : ψ = χ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    exact hC r
  · rintro ⟨q,b⟩
    have h := hX q b
    rw [BasedJetAlgebra.coeffClass_succ ε k q.val q.isLt b] at h
    exact h

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (V W : C.toScheme.affineOpens) (h : W.1 ≤ V.1) (k b : ℕ)

def fullBasedJetRestrictionRing :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
    BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) V.1) k →+*
    BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) W.1) k :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
  BasedJetAlgebra.map _ _ k (C.toScheme.presheaf.map (homOfLE h).op).hom
    ((fullTwistedCone X C f).left.presheaf.map (homOfLE
      ((TopologicalSpace.Opens.map (fullTwistedCone X C f).hom.base).monotone h)).op).hom
    (relativeJetScheme.chartFunctor_smul (fullTwistedCone X C f) h)
    (fun a => congrArg (fun φ : Γ((fullTwistedCone X C f).left,(fullTwistedCone X C f).hom ⁻¹ᵁ V.1) ⟶
      Γ(C.toScheme,W.1) => CommRingCat.Hom.hom φ a)
      (relativeJetScheme.augmentation_naturality (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) h))

theorem fullBasedJetRestrictionRing_coeff (n : ℕ)
    (a : Γ((fullTwistedCone X C f).left,(fullTwistedCone X C f).hom ⁻¹ᵁ V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
    fullBasedJetRestrictionRing X C f V W h k
      (BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k n a) =
      BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) W.1) k n
        (((fullTwistedCone X C f).left.presheaf.map (homOfLE
          ((TopologicalSpace.Opens.map (fullTwistedCone X C f).hom.base).monotone h)).op).hom a) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
  exact BasedJetAlgebra.map_coeffClass _ _ k _ _ _ _ n a

theorem fullBasedJetRestrictionRing_scalar (r : Γ(C.toScheme,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
    fullBasedJetRestrictionRing X C f V W h k (algebraMap Γ(C.toScheme,V.1) _ r) =
      algebraMap Γ(C.toScheme,W.1) _ ((C.toScheme.presheaf.map (homOfLE h).op).hom r) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
  exact BasedJetAlgebra.map_algebraMap _ _ k _ _ _ _ r

theorem fullRadialJetEval_coeff_restrict (n : ℕ) (hn : n ≤ k)
    (a : Γ((fullTwistedCone X C f).left,(fullTwistedCone X C f).hom ⁻¹ᵁ V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
    fullRadialJetEval X C f W k b
      (fullBasedJetRestrictionRing X C f V W h k
        (BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
          (fullConeSection X C f) (fullConeSection_over X C f) V.1) k n a)) =
      MvPolynomial.map (C.toScheme.presheaf.map (homOfLE h).op).hom
        (fullRadialJetEval X C f V k b
          (BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
            (fullConeSection X C f) (fullConeSection_over X C f) V.1) k n a)) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
  rw [fullBasedJetRestrictionRing_coeff,
    fullRadialJetEval_coeffClass X C f W k b n hn,
    fullRadialJetEval_coeffClass X C f V k b n hn,
    basedCoeff_eq_term k n hn,basedCoeff_eq_term k n hn]
  have e := RingHom.congr_fun (fullRadialGeometryRead_restrict X C f V W h k b) a
  have ec := congrArg (fun x : Trunc (MvPolynomial (Fin b) Γ(C.toScheme,W.1)) (k+1) =>
    term x ⟨n,Nat.lt_succ_of_le hn⟩) e
  rw [RingHom.comp_apply,RingHom.comp_apply] at ec
  change term (push (MvPolynomial.map (C.toScheme.presheaf.map (homOfLE h).op).hom) (k+1) _) _ = _ at ec
  rw [term_push] at ec
  exact ec.symm

theorem fullRadialJetEval_restrict :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
    (fullRadialJetEval X C f W k b).toRingHom.comp (fullBasedJetRestrictionRing X C f V W h k) =
      (MvPolynomial.map (C.toScheme.presheaf.map (homOfLE h).op).hom).comp
        (fullRadialJetEval X C f V k b).toRingHom := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
  apply basedJet_ringHom_ext
  · intro r
    dsimp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
    rw [fullBasedJetRestrictionRing_scalar,AlgHom.commutes,AlgHom.commutes]
    exact (MvPolynomial.map_C _ _).symm
  · intro q a
    exact fullRadialJetEval_coeff_restrict X C f V W h k b (q.val+1)
      (Nat.succ_le_of_lt q.isLt) a

end
end RationalCurves.JetAlgebra
