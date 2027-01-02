import RationalCurves.JetAlgebra.LocalWordFactorComparison

/-! The actual finite negative-line presentation is epimorphic. Local
preimages are built from actual homogeneous mixed-word coefficients and
the finite radial monomial decomposition; no global monomial lift is used. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k b p i m : ℕ) (hbk : b ≤ k)

section Affine
variable (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

include hf ha in
theorem fullNegativeWordPresentation_affine_surjective :
    Function.Surjective ((fullNegativeWordPresentation X C f k b p i m hbk).app V.1) := by
  classical
  let F := fullHighFamily X C f k b
  let G := fullRadialFamily X C f k b
  let A := moduleNegativePower (fullCurveLine X C f) (p+2*i)
  let W := fullActiveMixedWords X C f k b p i m
  let d (w : W) := m-F.mixedWordWeight G p i w.1
  letI : ∀ w : W, Fintype (weightedMonomials (fun q : Fin b => q.val+1) (d w)) :=
    fun w => fullRadialWeightFintype b (d w)
  let eF : ∀ j, Γ(F.source j,V.1) := fun _ => fullCurveDualFrame X C f U V hf ha
  let eG : ∀ j, Γ(G.source j,V.1) := fun _ => tensorSections (dual (fullCurveLine X C f))
    (dual (fullCurveLine X C f)) V.1 (fullCurveDualFrame X C f U V hf ha) (fullCurveDualFrame X C f U V hf ha)
  have hF := fullHighFamily_source_quasicoherent X C f k b
  have hG := fullRadialFamily_source_quasicoherent X C f k b
  have heF : ∀ j, IsFrame (F.source j) V.1 (eF j) := fun _ => fullCurveDualFrame_isFrame X C f U V hf ha
  have heG : ∀ j, IsFrame (G.source j) V.1 (eG j) := fun _ => fullRadialSourceFrame_isFrame X C f U V hf ha
  letI : ((F.mixedPower G p i m).1).IsQuasicoherent := F.mixedPower_quasicoherent G hF hG p i m
  letI : (F.coherentDoubleFactor G p i m).IsQuasicoherent :=
    (fullCoherentDoubleFactor_coherent X C f k b p i m).quasicoherent
  intro z
  obtain ⟨x,hx⟩ := affine_epi_sections_surjective (F.mixedToDoubleFactor G p i m) V z
  obtain ⟨c,hc⟩ := fullMixedSection_word_sum X C f k V F G eF eG p i m hF hG heF heG x
  let s (w : W) : Γ(G.wordSource i w.1.2 ⊗ F.wordSource p w.1.1,V.1) :=
    tensorSections (G.wordSource i w.1.2) (F.wordSource p w.1.1) V.1
      (G.wordSection V.1 eG i w.1.2) (F.wordSection V.1 eF p w.1.1)
  let qcoeff (w : W) : Γ(fullRadialWeightPiece C b (d w),V.1) :=
    (fullRadialWeightMap X C f k b (d w)).app V.1 (c w)
  let r (w : W) (q : weightedMonomials (fun q : Fin b => q.val+1) (d w)) : Γ(C.toScheme,V.1) :=
    (fullRadialWeightProjection C b (d w) q).app V.1 (qcoeff w)
  let t (w : W) (q : weightedMonomials (fun q : Fin b => q.val+1) (d w)) : Γ(A,V.1) :=
    (fullMixedWordNegativeIso X C f k b p i w.1.1 w.1.2).hom.app V.1 (r w q • s w)
  let L : fullNegativeWordLabels X C f k b p i m → C.toScheme.Modules := fun _ => A
  let v : Γ(biproduct (C := C.toScheme.Modules) L,V.1) :=
    ∑ w : W, ∑ q : weightedMonomials (fun q : Fin b => q.val+1) (d w),
      (biproduct.ι (C := C.toScheme.Modules) L ⟨w,q⟩).app V.1 (t w q)
  have hw (w : W) : (F.mixedToDoubleFactor G p i m).app V.1
      (fullLocalMixedWordProduct X C f k V F G eF eG p i m w (c w)) =
      ∑ q : weightedMonomials (fun q : Fin b => q.val+1) (d w),
        (fullNegativeWordMap X C f k b p i m hbk ⟨w,q⟩).app V.1 (t w q) :=
    (fullLocalMixedWordProduct_toFactor X C f k b p i m hbk V eF eG w (c w)).trans
      (fullNegativeWord_basis_sum X C f k b p i m hbk V.1 w (qcoeff w) (s w))
  have hp : (fullNegativeWordPresentation X C f k b p i m hbk).app V.1 v =
      ∑ w : W, ∑ q : weightedMonomials (fun q : Fin b => q.val+1) (d w),
        (fullNegativeWordMap X C f k b p i m hbk ⟨w,q⟩).app V.1 (t w q) := by
    dsimp only [v]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro w hw
    apply Finset.sum_congr rfl
    intro q hq
    exact congrArg (fun φ => Hom.app φ V.1 (t w q))
      (biproduct.ι_desc (C := C.toScheme.Modules) (fullNegativeWordMap X C f k b p i m hbk) ⟨w,q⟩)
  have hsum : (F.mixedToDoubleFactor G p i m).app V.1 x =
      ∑ w : W, (F.mixedToDoubleFactor G p i m).app V.1
        (fullLocalMixedWordProduct X C f k V F G eF eG p i m w (c w)) :=
    (congrArg ((F.mixedToDoubleFactor G p i m).app V.1) hc).trans
      (map_sum ((F.mixedToDoubleFactor G p i m).app V.1).hom _ _)
  refine ⟨v,hp.trans ?_⟩
  exact (Finset.sum_congr rfl (fun w hw' => (hw w).symm)).trans (hsum.symm.trans hx)
end Affine

theorem fullNegativeWordPresentation_epi : Epi (fullNegativeWordPresentation X C f k b p i m hbk) := by
  rw [epi_iff_locally_surjective_sections]
  intro B z c hc
  obtain ⟨U,V,hf,hVB,hcV,a,ha,j,hj⟩ := fullSeed_unit_charts_le X C f B c hc
  obtain ⟨v,hv⟩ := fullNegativeWordPresentation_affine_surjective X C f k b p i m hbk U V hf ha
    (((fullCoherentDoubleFactor X C f k b p i m).presheaf.map (homOfLE hVB).op) z)
  exact ⟨V.1,hVB,hcV,v,hv⟩

end
end RationalCurves.JetAlgebra
