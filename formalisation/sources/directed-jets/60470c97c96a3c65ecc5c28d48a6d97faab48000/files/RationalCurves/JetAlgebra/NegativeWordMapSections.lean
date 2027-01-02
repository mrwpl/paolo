import RationalCurves.JetAlgebra.WordCoefficientMaps

/-! The actual finite negative-line family on local scalar multiples of
the actual word-source sections. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k b p i m : ℕ) (hbk : b ≤ k)

theorem fullNegativeWordMap_app (B : C.toScheme.Opens)
    (z : fullNegativeWordLabels X C f k b p i m) (r : Γ(C.toScheme,B))
    (v : Γ((fullRadialFamily X C f k b).wordSource i z.1.1.2 ⊗
      (fullHighFamily X C f k b).wordSource p z.1.1.1,B)) :
    let w := z.1.1
    let W := (fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w
    let d := m-W
    let P := (fullRadialFamily X C f k b).wordSource i w.2 ⊗ (fullHighFamily X C f k b).wordSource p w.1
    let h : d+W=m := Nat.sub_add_cancel z.1.2
    (fullNegativeWordMap X C f k b p i m hbk z).app B
      ((fullMixedWordNegativeIso X C f k b p i w.1 w.2).hom.app B (r • v)) =
    (eqToHom (congrArg (fun n => (fullHighFamily X C f k b).coherentDoubleFactor
      (fullRadialFamily X C f k b) p i n) h)).app B
      ((fullWordRadialFactorMap X C f k b p i d hbk w).app B
        (tensorSections (fullRadialWeightPiece C b d) P B
          ((fullRadialWeightInjection C b d z.2).app B r) v)) := by
  let F := fullHighFamily X C f k b
  let G := fullRadialFamily X C f k b
  let w := z.1.1
  let W := F.mixedWordWeight G p i w
  let d := m-W
  let P := G.wordSource i w.2 ⊗ F.wordSource p w.1
  let e := fullMixedWordNegativeIso X C f k b p i w.1 w.2
  let ι := fullRadialWeightInjection C b d z.2
  let φ := fullWordRadialFactorMap X C f k b p i d hbk w
  let h : d+W=m := Nat.sub_add_cancel z.1.2
  let η := eqToHom (congrArg (fun n => F.coherentDoubleFactor G p i n) h)
  have he : e.inv.app B (e.hom.app B (r • v)) = r • v :=
    congrArg (fun ψ => Hom.app ψ B (r • v)) e.hom_inv_id
  have hu := leftUnitor_inv_app_scalar_tensor P B r v
  have ht := tensorHom_tensorSections ι (𝟙 P) B r v
  have hs : (ι ⊗ₘ 𝟙 P).app B ((λ_ P).inv.app B (e.inv.app B (e.hom.app B (r • v)))) =
      tensorSections (fullRadialWeightPiece C b d) P B (ι.app B r) v :=
    (congrArg (fun s => (ι ⊗ₘ 𝟙 P).app B ((λ_ P).inv.app B s)) he).trans
      ((congrArg ((ι ⊗ₘ 𝟙 P).app B) hu).trans ht)
  change η.app B (φ.app B
    ((ι ⊗ₘ 𝟙 P).app B ((λ_ P).inv.app B (e.inv.app B (e.hom.app B (r • v)))))) =
      η.app B (φ.app B (tensorSections (fullRadialWeightPiece C b d) P B (ι.app B r) v))
  exact congrArg (fun s => η.app B (φ.app B s)) hs

end
end RationalCurves.JetAlgebra
