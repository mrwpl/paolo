import RationalCurves.JetAlgebra.MixedWordSectionRead

/-! Finite homogeneous product-word expansions of actual mixed-power
sections. Every residual coefficient has precisely the remaining weight. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι κ : Type}
  (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ)

def mixedWordWeight (p i : ℕ) (w : (Fin p → ι) × (Fin i → κ)) : ℕ :=
  G.wordWeight i w.2+F.wordWeight p w.1
end HomogeneousFamily

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k : ℕ) (V : C.toScheme.affineOpens)
  {ι κ : Type} [Fintype ι] [Fintype κ]
  (F : HomogeneousFamily (fullJetAlgebra X C f k) ι)
  (G : HomogeneousFamily (fullJetAlgebra X C f k) κ)
  (eF : ∀ j, Γ(F.source j,V.1)) (eG : ∀ j, Γ(G.source j,V.1))

theorem fullMixedWordGenerator_mem_grading (p i : ℕ) (w : (Fin p → ι) × (Fin i → κ)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    mixedWord (fullFamilyFrameGenerator X C f k V F eF) (fullFamilyFrameGenerator X C f k V G eG) p i w ∈
      BasedJetAlgebra.grading (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k (F.mixedWordWeight G p i w) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let 𝒜 := BasedJetAlgebra.grading (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  have hr := fullMixedWordMap_read X C f k V F G eF eG p w.1 i w.2
  have he := hr.trans (mul_comm _ _)
  exact Eq.mp (congrArg (fun z => z ∈ 𝒜 (F.mixedWordWeight G p i w)) he)
    (jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ _)

theorem fullMixedWord_coefficients (hF : ∀ j, (F.source j).IsQuasicoherent)
    (hG : ∀ j, (G.source j).IsQuasicoherent)
    (heF : ∀ j, IsFrame (F.source j) V.1 (eF j))
    (heG : ∀ j, IsFrame (G.source j) V.1 (eG j)) (p i m : ℕ)
    (x : Γ((F.mixedPower G p i m).1,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    let 𝒜 := BasedJetAlgebra.grading (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
    ∃ c : ∀ w : {w : (Fin p → ι) × (Fin i → κ) // F.mixedWordWeight G p i w ≤ m},
        𝒜 (m-F.mixedWordWeight G p i w.1),
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m ((F.mixedPower G p i m).2.app V.1 x) =
      ∑ w, (c w : BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k) *
        mixedWord (fullFamilyFrameGenerator X C f k V F eF) (fullFamilyFrameGenerator X C f k V G eG) p i w.1 := by
  classical
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let B := BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let 𝒜 := BasedJetAlgebra.grading (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let gF := fullFamilyFrameGenerator X C f k V F eF
  let gG := fullFamilyFrameGenerator X C f k V G eG
  let y := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V m ((F.mixedPower G p i m).2.app V.1 x)
  have hm := fullMixedPowerSection_mem_ideal X C f k V F G eF eG hF hG heF heG p i m x
  have hspan := span_mixedWords gF gG p i
  have hmem : y ∈ Ideal.span (Set.range (mixedWord gF gG p i)) :=
    Eq.mpr (congrArg (fun I : Ideal B => y ∈ I) hspan) hm
  exact homogeneous_ideal_active_coefficients 𝒜 (F.mixedWordWeight G p i) (mixedWord gF gG p i)
    (fullMixedWordGenerator_mem_grading X C f k V F G eF eG p i) m y
    (jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ _) hmem

end
end RationalCurves.JetAlgebra
