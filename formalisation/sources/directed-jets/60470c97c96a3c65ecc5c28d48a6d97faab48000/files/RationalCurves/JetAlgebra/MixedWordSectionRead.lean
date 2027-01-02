import RationalCurves.JetAlgebra.WordSectionRead

/-! The actual high/radial word morphism reads as the product of its
actual generator readings, with radial words first as in its source. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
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
  (p : ℕ) (a : Fin p → ι)

theorem fullMixedWordMap_read (i : ℕ) : ∀ c : Fin i → κ,
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V (G.wordWeight i c+F.wordWeight p a)
      ((F.mixedWordMap G p a i c).app V.1
        (tensorSections (G.wordSource i c) (F.wordSource p a) V.1
          (G.wordSection V.1 eG i c) (F.wordSection V.1 eF p a))) =
      generatorWord (fullFamilyFrameGenerator X C f k V G eG) i c *
        generatorWord (fullFamilyFrameGenerator X C f k V F eF) p a := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let S := fullJetAlgebra X C f k
  let gF := fullFamilyFrameGenerator X C f k V F eF
  let gG := fullFamilyFrameGenerator X C f k V G eG
  let js := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V
  let wF := F.wordWeight p a
  let sF := F.wordSection V.1 eF p a
  induction i with
  | zero =>
    intro c
    have hu : (λ_ (F.wordSource p a)).hom.app V.1
        (tensorSections (𝟙_ C.toScheme.Modules) (F.wordSource p a) V.1
          (1 : Γ(C.toScheme,V.1)) sF) = sF :=
      (leftUnitor_app_tensorSections (F.wordSource p a) V.1 1 sF).trans (one_smul _ _)
    have hc : wF = G.wordWeight 0 c+wF := by simp [HomogeneousFamily.wordWeight]
    have hcast := fullJetSection_cast X C f k V wF (G.wordWeight 0 c+wF) hc
      ((F.wordMap p a).app V.1 ((λ_ (F.wordSource p a)).hom.app V.1
        (tensorSections (𝟙_ C.toScheme.Modules) (F.wordSource p a) V.1
          (1 : Γ(C.toScheme,V.1)) sF)))
    have hz : generatorWord gG 0 c = 1 := by simp [generatorWord]
    exact hcast.trans ((congrArg (fun z => js wF ((F.wordMap p a).app V.1 z)) hu).trans
      ((fullWordMap_read X C f k V F eF p a).trans
        ((one_mul (generatorWord gF p a)).symm.trans
          (congrArg (fun z => z * generatorWord gF p a) hz.symm))))
  | succ i ih =>
    intro c
    let t := fun j : Fin i => c j.succ
    let sG := G.wordSection V.1 eG i t
    let q := G.weight (c 0)
    let n := G.wordWeight i t+wF
    let τ := tensorSections (G.source (c 0) ⊗ G.wordSource i t) (F.wordSource p a) V.1
      (tensorSections (G.source (c 0)) (G.wordSource i t) V.1 (eG (c 0)) sG) sF
    have hα := associator_app_tensorSections (G.source (c 0)) (G.wordSource i t) (F.wordSource p a)
      V.1 (eG (c 0)) sG sF
    have hν := tensorHom_tensorSections (G.arrow (c 0)) (F.mixedWordMap G p a i t) V.1
      (eG (c 0)) (tensorSections (G.wordSource i t) (F.wordSource p a) V.1 sG sF)
    have hn : q+n = G.wordWeight (i+1) c+wF := by
      dsimp only [q,n,t]
      rw [G.wordWeight_succ]
      omega
    have hcast := fullJetSection_cast X C f k V (q+n) (G.wordWeight (i+1) c+wF) hn
      ((S.mul q n).app V.1
        ((G.arrow (c 0) ⊗ₘ F.mixedWordMap G p a i t).app V.1
          ((α_ (G.source (c 0)) (G.wordSource i t) (F.wordSource p a)).hom.app V.1 τ)))
    have hcomb := (congrArg ((G.arrow (c 0) ⊗ₘ F.mixedWordMap G p a i t).app V.1) hα).trans hν
    have hread := hcast.trans
      ((congrArg (fun z => js (q+n) ((S.mul q n).app V.1 z)) hcomb).trans
        (fullJetSection_mul X C f k V q n _ _))
    refine hread.trans ?_
    change gG (c 0) * js n ((F.mixedWordMap G p a i t).app V.1
      (tensorSections (G.wordSource i t) (F.wordSource p a) V.1 sG sF)) =
        generatorWord gG (i+1) c * generatorWord gF p a
    exact (congrArg (fun z => gG (c 0) * z) (ih t)).trans
      ((mul_assoc (gG (c 0)) (generatorWord gG i t) (generatorWord gF p a)).symm.trans
        (congrArg (fun z => z * generatorWord gF p a)
          (Fin.prod_univ_succ (fun j => gG (c j))).symm))

end
end RationalCurves.JetAlgebra
