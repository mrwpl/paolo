import RationalCurves.JetAlgebra.CurveScaleFunctions
import RationalCurves.JetAlgebra.ActualRadialJet

/-! Reading the actual radial scheme jet in the actual curve-frame
coordinates. The coefficient convention of the pinned jet algebra is
compared explicitly with the original truncated-coefficient convention. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.AffinePoint RationalCurves.Jets
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

theorem specUnit_read {R : Type u} [CommRing R] (v : Rˣ) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      (specUnit v : Γ(space R,⊤)) = (v : R) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id (v : R)

theorem basedCoeff_eq_term {S : Type u} [CommRing S] (k n : ℕ) (hn : n ≤ k)
    (z : Trunc S (k+1)) :
    MiyaokaMori.Jet.TruncatedJetRing.coeff k n hn z = term z ⟨n,Nat.lt_succ_of_le hn⟩ := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  change MiyaokaMori.Jet.TruncatedJetRing.coeff k n hn (MiyaokaMori.Jet.jetProjection S k p) =
    term (reduce (k+1) p) _
  rw [MiyaokaMori.Jet.TruncatedJetRing.coeff_jetProjection, term_reduce]

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem fullSeed_read (V : C.toScheme.affineOpens) {R : Type u} [CommRing R]
    (α : Γ(C.toScheme,V.1) →+* R)
    (h : ⊤ ≤ (point V.2 α ≫ fullConeSection X C f) ⁻¹ᵁ ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    read (point V.2 α ≫ fullConeSection X C f) h =
      α.comp (relativeJetScheme.augmentation (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) V.1).toRingHom := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  apply point_inj (V.2.preimage (fullTwistedCone X C f).hom)
  rw [point_read]
  exact along V.2 (fullConeSection X C f) (V.2.preimage (fullTwistedCone X C f).hom)
    (relativeJetScheme.section_preimage_le (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) V.1) α

variable (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b : ℕ)

theorem fullRadialRead_frame (j : Fin ((fullJetData X).N+1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    basedJetGeometryRead (fullTwistedCone X C f) V k (fullGeometricRadialJet X C f V k b)
      (fullGeometricRadialJet_over X C f V k b) (fullCurveFrameFunctions X C f U V hf ha j) =
      constants k (MvPolynomial.C
        (relativeJetScheme.augmentation (fullTwistedCone X C f) (fullConeSection X C f)
          (fullConeSection_over X C f) V.1 (fullCurveFrameFunctions X C f U V hf ha j))) *
        radialScalar Γ(C.toScheme,V.1) k b := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let R : Type u := Γ(C.toScheme,V.1)
  let S := MvPolynomial (Fin b) R
  let T := Trunc S (k+1)
  let W : Scheme.{u} := space T
  let t : W ⟶ C.toScheme := radialJetBase C V k b
  let v : Γ(W,⊤)ˣ := radialJetUnit C V k b
  let p : W ⟶ (fullTwistedCone X C f).left := t ≫ fullConeSection X C f
  let F : Γ((fullTwistedCone X C f).left,(fullTwistedCone X C f).hom ⁻¹ᵁ V.1) :=
    fullCurveFrameFunctions X C f U V hf ha j
  let readSpec : Γ(W,⊤) →+* T := (Scheme.ΓSpecIso (CommRingCat.of T)).hom.hom
  have ht : ⊤ ≤ t ⁻¹ᵁ V.1 := lands V.2 _
  have hs : ⊤ ≤ fullScaledSeed X C f t v ⁻¹ᵁ ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1) := by
    rw [fullScaledSeed_preimage]
    exact ht
  have hp : ⊤ ≤ p ⁻¹ᵁ ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1) := by
    rw [fullSeed_preimage]
    exact ht
  have e := fullCurveFrameFunctions_scale X C f U V hf ha t v ⊤ hs hp j
  have restop (z : Γ(W,⊤)) :
      (W.presheaf.map (homOfLE (show (⊤ : W.Opens) ≤ ⊤ from le_top)).op).hom z = z := by
    change (W.presheaf.map (𝟙 _)).hom z = z
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [restop] at e
  have eq := congrArg readSpec e
  rw [map_mul] at eq
  have ev : readSpec (v : Γ(W,⊤)) = radialScalar R k b :=
    (specUnit_read (radialScalarUnit R k b)).trans (radialScalarUnit_val R k b)
  have ep := DFunLike.congr_fun
    (fullSeed_read X C f V ((constants k).comp (MvPolynomial.C : R →+* S)) hp) F
  change readSpec ((fullScaledSeed X C f t v).appLE
    ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1) ⊤ hs F) = _
  rw [eq, ev]
  change radialScalar R k b * read p hp F = _
  dsimp only [p, t, radialJetBase]
  rw [ep]
  exact mul_comm _ _

end
end RationalCurves.JetAlgebra
