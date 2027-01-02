import RationalCurves.JetAlgebra.FrameRadialQuotient

/-! Naturality of the actual universal radial morphism when restricting
the affine base open. The scalar coefficients are intrinsic polynomial
variables and do not depend on a chosen cone frame. -/

open CategoryTheory AlgebraicGeometry RationalCurves.AffinePoint RationalCurves.Jets
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem radialScalar_map {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (k b : ℕ) :
    push (MvPolynomial.map φ) (k+1) (radialScalar R k b) = radialScalar S k b := by
  apply term_ext
  intro i
  cases i using Fin.cases with
  | zero => rw [term_push, term_center, radialScalar_center, map_one, term_center, radialScalar_center]
  | succ q =>
    rw [term_push,radialScalar_block,radialScalar_block]
    by_cases h : q.val < b
    · simp only [dif_pos h,MvPolynomial.map_X]
    · simp only [dif_neg h,map_zero]

theorem radialScalarUnit_map {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (k b : ℕ) :
    Units.map (push (MvPolynomial.map φ) (k+1)).toMonoidHom (radialScalarUnit R k b) =
      radialScalarUnit S k b := by
  apply Units.ext
  exact radialScalar_map φ k b

theorem point_restrict {Y : Scheme.{u}} (V W : Y.affineOpens) (h : W.1 ≤ V.1)
    {R : Type u} [CommRing R] (φ : Γ(Y,W.1) →+* R) :
    point W.2 φ = point V.2 (φ.comp (Y.presheaf.map (homOfLE h).op).hom) := by
  have e := along W.2 (𝟙 Y) V.2 h φ
  rw [Category.comp_id] at e
  simpa only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp] using e

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (V W : C.toScheme.affineOpens) (h : W.1 ≤ V.1) (k b : ℕ)

def radialRestrictionRing :
    Trunc (MvPolynomial (Fin b) Γ(C.toScheme,V.1)) (k+1) →+*
      Trunc (MvPolynomial (Fin b) Γ(C.toScheme,W.1)) (k+1) :=
  push (MvPolynomial.map (C.toScheme.presheaf.map (homOfLE h).op).hom) (k+1)

theorem radialJetBase_restrict :
    Spec.map (CommRingCat.ofHom (radialRestrictionRing C V W h k b)) ≫
      radialJetBase C V k b = radialJetBase C W k b := by
  dsimp only [radialJetBase]
  rw [change_ring, point_restrict V W h]
  apply congrArg (point V.2)
  ext r
  change push (MvPolynomial.map (C.toScheme.presheaf.map (homOfLE h).op).hom) (k+1)
      (reduce (k+1) (Polynomial.C (MvPolynomial.C r))) =
    reduce (k+1) (Polynomial.C (MvPolynomial.C ((C.toScheme.presheaf.map (homOfLE h).op).hom r)))
  rw [push_C,MvPolynomial.map_C]

theorem radialJetUnit_restrict :
    Units.map (Spec.map (CommRingCat.ofHom (radialRestrictionRing C V W h k b))).appTop.hom.toMonoidHom
      (radialJetUnit C V k b) = radialJetUnit C W k b := by
  dsimp only [radialJetUnit]
  rw [specUnit_naturality]
  change specUnit (Units.map (push
    (MvPolynomial.map (C.toScheme.presheaf.map (homOfLE h).op).hom) (k+1)).toMonoidHom
      (radialScalarUnit Γ(C.toScheme,V.1) k b)) = _
  rw [radialScalarUnit_map]

theorem fullGeometricRadialJet_restrict :
    Spec.map (CommRingCat.ofHom (radialRestrictionRing C V W h k b)) ≫
      fullGeometricRadialJet X C f V k b = fullGeometricRadialJet X C f W k b := by
  dsimp only [fullGeometricRadialJet]
  let j : space (Trunc (MvPolynomial (Fin b) Γ(C.toScheme,W.1)) (k+1)) ⟶
      space (Trunc (MvPolynomial (Fin b) Γ(C.toScheme,V.1)) (k+1)) :=
    Spec.map (CommRingCat.ofHom (radialRestrictionRing C V W h k b))
  exact (fullScaledSeed_precomp X C f j (radialJetBase C V k b) (radialJetUnit C V k b)).trans
    (congrArg₂ (fun (t : space (Trunc (MvPolynomial (Fin b) Γ(C.toScheme,W.1)) (k+1)) ⟶ C.toScheme)
        (v : Γ(space (Trunc (MvPolynomial (Fin b) Γ(C.toScheme,W.1)) (k+1)),⊤)ˣ) =>
          fullScaledSeed X C f t v)
      (radialJetBase_restrict C V W h k b) (radialJetUnit_restrict C V W h k b))

end
end RationalCurves.JetAlgebra
