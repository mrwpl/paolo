import RationalCurves.JetAlgebra.NegativeWordPresentation

/-! Global radial coefficient maps for actual word sources, and their
comparison with the original coefficient multiplication on sections. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem leftUnitor_inv_app_scalar_tensor {Y : Scheme.{u}} (P : Y.Modules) (V : Y.Opens)
    (r : Γ(Y,V)) (v : Γ(P,V)) :
    (λ_ P).inv.app V (r • v) = tensorSections (𝟙_ Y.Modules) P V r v := by
  have h := leftUnitor_app_tensorSections P V r v
  have hi := congrArg (fun φ => Hom.app φ V (tensorSections (𝟙_ Y.Modules) P V r v)) (λ_ P).hom_inv_id
  exact (congrArg ((λ_ P).inv.app V) h).symm.trans hi

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k b p i d : ℕ) (hbk : b ≤ k)
  (w : (Fin p → highLabels X k b) × (Fin i → radialLabels X k b))

def fullWordRadialFactorMap :
    fullRadialWeightPiece C b d ⊗
      ((fullRadialFamily X C f k b).wordSource i w.2 ⊗ (fullHighFamily X C f k b).wordSource p w.1) ⟶
    (fullHighFamily X C f k b).coherentDoubleFactor (fullRadialFamily X C f k b) p i
      (d+(fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w) :=
  (fullRadialWeightPiece C b d ◁ (fullHighFamily X C f k b).mixedWordLift (fullRadialFamily X C f k b) p w.1 i w.2) ≫
    fullMixedRadialAction X C f k b p i d
      ((fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w) hbk

theorem fullWordRadialFactorMap_comp :
    (fullRadialWeightMap X C f k b d ▷
      ((fullRadialFamily X C f k b).wordSource i w.2 ⊗ (fullHighFamily X C f k b).wordSource p w.1)) ≫
      fullWordRadialFactorMap X C f k b p i d hbk w =
    ((fullJetAlgebra X C f k).part d ◁ (fullHighFamily X C f k b).mixedWordLift
      (fullRadialFamily X C f k b) p w.1 i w.2) ≫
      fullMixedCoefficientFactorMap X C f k b p i d
        ((fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w) := by
  dsimp only [fullWordRadialFactorMap]
  rw [← whisker_exchange_assoc]
  exact congrArg
    (fun φ => ((fullJetAlgebra X C f k).part d ◁ (fullHighFamily X C f k b).mixedWordLift
      (fullRadialFamily X C f k b) p w.1 i w.2) ≫ φ)
    (fullMixedRadialAction_comp X C f k b p i d
      ((fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w) hbk)

theorem fullWordRadialFactorMap_app_coeff (V : C.toScheme.affineOpens)
    (c : Γ((fullJetAlgebra X C f k).part d,V.1))
    (v : Γ((fullRadialFamily X C f k b).wordSource i w.2 ⊗ (fullHighFamily X C f k b).wordSource p w.1,V.1)) :
    (fullWordRadialFactorMap X C f k b p i d hbk w).app V.1
      (tensorSections (fullRadialWeightPiece C b d)
        ((fullRadialFamily X C f k b).wordSource i w.2 ⊗ (fullHighFamily X C f k b).wordSource p w.1) V.1
        ((fullRadialWeightMap X C f k b d).app V.1 c) v) =
    (fullMixedCoefficientFactorMap X C f k b p i d
      ((fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w)).app V.1
      (tensorSections ((fullJetAlgebra X C f k).part d)
        ((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i
          ((fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w)).1 V.1 c
        (((fullHighFamily X C f k b).mixedWordLift (fullRadialFamily X C f k b) p w.1 i w.2).app V.1 v)) := by
  let P := (fullRadialFamily X C f k b).wordSource i w.2 ⊗ (fullHighFamily X C f k b).wordSource p w.1
  let L := (fullHighFamily X C f k b).mixedWordLift (fullRadialFamily X C f k b) p w.1 i w.2
  have hpre : (fullRadialWeightMap X C f k b d ▷ P).app V.1
      (tensorSections ((fullJetAlgebra X C f k).part d) P V.1 c v) =
      tensorSections (fullRadialWeightPiece C b d) P V.1 ((fullRadialWeightMap X C f k b d).app V.1 c) v := by
    rw [← tensorHom_id]
    exact tensorHom_tensorSections (fullRadialWeightMap X C f k b d) (𝟙 P) V.1 c v
  have hpost := whiskerLeft_app_tensorSections ((fullJetAlgebra X C f k).part d) L V.1 c v
  have he := congrArg (fun φ => Hom.app φ V.1 (tensorSections ((fullJetAlgebra X C f k).part d) P V.1 c v))
    (fullWordRadialFactorMap_comp X C f k b p i d hbk w)
  exact (congrArg ((fullWordRadialFactorMap X C f k b p i d hbk w).app V.1) hpre.symm).trans
    (he.trans (congrArg ((fullMixedCoefficientFactorMap X C f k b p i d
      ((fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w)).app V.1) hpost))

end
end RationalCurves.JetAlgebra
