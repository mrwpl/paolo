import RationalCurves.JetAlgebra.RadialWordBasisSums

/-! The actual local mixed-word product maps to the globally descended
word coefficient expression in the coherent double factor. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k b p i m : ℕ) (hbk : b ≤ k) (V : C.toScheme.affineOpens)
  (eF : ∀ j, Γ((fullHighFamily X C f k b).source j,V.1))
  (eG : ∀ j, Γ((fullRadialFamily X C f k b).source j,V.1))

theorem fullLocalMixedWordProduct_toFactor (w : fullActiveMixedWords X C f k b p i m)
    (c : Γ((fullJetAlgebra X C f k).part (m-(fullHighFamily X C f k b).mixedWordWeight
      (fullRadialFamily X C f k b) p i w.1),V.1)) :
    let F := fullHighFamily X C f k b
    let G := fullRadialFamily X C f k b
    let W := F.mixedWordWeight G p i w.1
    let d := m-W
    let P := G.wordSource i w.1.2 ⊗ F.wordSource p w.1.1
    let v := tensorSections (G.wordSource i w.1.2) (F.wordSource p w.1.1) V.1
      (G.wordSection V.1 eG i w.1.2) (F.wordSection V.1 eF p w.1.1)
    let h : d+W=m := Nat.sub_add_cancel w.2
    (F.mixedToDoubleFactor G p i m).app V.1
      (fullLocalMixedWordProduct X C f k V F G eF eG p i m w c) =
    (eqToHom (congrArg (fun n => F.coherentDoubleFactor G p i n) h)).app V.1
      ((fullWordRadialFactorMap X C f k b p i d hbk w.1).app V.1
        (tensorSections (fullRadialWeightPiece C b d) P V.1
          ((fullRadialWeightMap X C f k b d).app V.1 c) v)) := by
  let F := fullHighFamily X C f k b
  let G := fullRadialFamily X C f k b
  let W := F.mixedWordWeight G p i w.1
  let d := m-W
  let P := G.wordSource i w.1.2 ⊗ F.wordSource p w.1.1
  let v := tensorSections (G.wordSource i w.1.2) (F.wordSource p w.1.1) V.1
    (G.wordSection V.1 eG i w.1.2) (F.wordSection V.1 eF p w.1.1)
  let y := (F.mixedScalarAction G p i d W).app V.1
    (tensorSections ((fullJetAlgebra X C f k).part d) (F.mixedPower G p i W).1 V.1 c
      ((F.mixedWordLift G p w.1.1 i w.1.2).app V.1 v))
  let h : d+W=m := Nat.sub_add_cancel w.2
  have ht := F.mixedToDoubleFactor_cast_app G p i (d+W) m h V.1 y
  have hc := fullWordRadialFactorMap_app_coeff X C f k b p i d hbk w.1 V c v
  exact ht.trans (congrArg ((eqToHom (congrArg (fun n => F.coherentDoubleFactor G p i n) h)).app V.1) hc.symm)

end
end RationalCurves.JetAlgebra
