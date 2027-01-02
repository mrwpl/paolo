import RationalCurves.JetAlgebra.MixedWordProductRead

/-! Actual finite word-sum decompositions inside the coherent mixed
power itself, with all residual weights transported to m. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k : ℕ) (V : C.toScheme.affineOpens)
  {ι κ : Type} [Fintype ι] [Fintype κ]
  (F : HomogeneousFamily (fullJetAlgebra X C f k) ι)
  (G : HomogeneousFamily (fullJetAlgebra X C f k) κ)
  (eF : ∀ j, Γ(F.source j,V.1)) (eG : ∀ j, Γ(G.source j,V.1))
  (p i m : ℕ)

def fullLocalMixedWordProduct (w : {w : (Fin p → ι) × (Fin i → κ) // F.mixedWordWeight G p i w ≤ m})
    (c : Γ((fullJetAlgebra X C f k).part (m-F.mixedWordWeight G p i w.1),V.1)) :
    Γ((F.mixedPower G p i m).1,V.1) :=
  let W := F.mixedWordWeight G p i w.1
  let d := m-W
  let v := tensorSections (G.wordSource i w.1.2) (F.wordSource p w.1.1) V.1
    (G.wordSection V.1 eG i w.1.2) (F.wordSection V.1 eF p w.1.1)
  (eqToHom (congrArg (fun n => (F.mixedPower G p i n).1) (Nat.sub_add_cancel w.2))).app V.1
    ((F.mixedScalarAction G p i d W).app V.1
      (tensorSections ((fullJetAlgebra X C f k).part d) (F.mixedPower G p i W).1 V.1 c
        ((F.mixedWordLift G p w.1.1 i w.1.2).app V.1 v)))

theorem fullLocalMixedWordProduct_read
    (w : {w : (Fin p → ι) × (Fin i → κ) // F.mixedWordWeight G p i w ≤ m})
    (c : Γ((fullJetAlgebra X C f k).part (m-F.mixedWordWeight G p i w.1),V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m
      ((F.mixedPower G p i m).2.app V.1 (fullLocalMixedWordProduct X C f k V F G eF eG p i m w c)) =
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V (m-F.mixedWordWeight G p i w.1) c *
      mixedWord (fullFamilyFrameGenerator X C f k V F eF) (fullFamilyFrameGenerator X C f k V G eG) p i w.1 :=
  fullMixedWordProduct_cast_read X C f k V F G eF eG p i w.1 (m-F.mixedWordWeight G p i w.1)
    m (Nat.sub_add_cancel w.2) c

theorem fullMixedSection_word_sum (hF : ∀ j, (F.source j).IsQuasicoherent)
    (hG : ∀ j, (G.source j).IsQuasicoherent)
    (heF : ∀ j, IsFrame (F.source j) V.1 (eF j))
    (heG : ∀ j, IsFrame (G.source j) V.1 (eG j)) (x : Γ((F.mixedPower G p i m).1,V.1)) :
    ∃ c : ∀ w : {w : (Fin p → ι) × (Fin i → κ) // F.mixedWordWeight G p i w ≤ m},
        Γ((fullJetAlgebra X C f k).part (m-F.mixedWordWeight G p i w.1),V.1),
      x = ∑ w, fullLocalMixedWordProduct X C f k V F G eF eG p i m w (c w) := by
  classical
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let B := BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let js := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V
  obtain ⟨a,ha⟩ := fullMixedWord_coefficients X C f k V F G eF eG hF hG heF heG p i m x
  have H : ∀ w : {w : (Fin p → ι) × (Fin i → κ) // F.mixedWordWeight G p i w ≤ m},
      ∃ c : Γ((fullJetAlgebra X C f k).part (m-F.mixedWordWeight G p i w.1),V.1),
        js (m-F.mixedWordWeight G p i w.1) c = (a w : B) := fun w =>
    jetLinearPiece.exists_jetSection_eq _ _ _ _ _ _ (a w : B) (a w).2
  choose c hc using H
  refine ⟨c,?_⟩
  letI := F.mixedPower_mono G p i m
  apply mono_app_injective (F.mixedPower G p i m).2 V.1
  apply jetLinearPiece.jetSection_injective _ _ _ _ _ _
  change (jetLinearPiece.jetSectionLin _ _ _ k V m) ((F.mixedPower G p i m).2.app V.1 x) =
    (jetLinearPiece.jetSectionLin _ _ _ k V m)
      ((F.mixedPower G p i m).2.app V.1 (∑ w, fullLocalMixedWordProduct X C f k V F G eF eG p i m w (c w)))
  simp only [map_sum,jetLinearPiece.jetSectionLin_apply]
  refine ha.trans (Finset.sum_congr rfl (fun w hw => ?_))
  exact ((fullLocalMixedWordProduct_read X C f k V F G eF eG p i m w (c w)).trans
    (congrArg (fun z => z * mixedWord (fullFamilyFrameGenerator X C f k V F eF)
      (fullFamilyFrameGenerator X C f k V G eG) p i w.1) (hc w))).symm

end
end RationalCurves.JetAlgebra
