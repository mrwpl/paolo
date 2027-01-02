import RationalCurves.JetAlgebra.LocalMixedWordSums

/-! Finite radial monomial decomposition under the actual word coefficient
map, identified termwise with the actual negative-line family. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem tensorSections_finset_sum_left {Y : Scheme.{u}} (A B : Y.Modules)
    {V : Y.Opens} {α : Type*} (s : Finset α) (x : α → Γ(A,V)) (y : Γ(B,V)) :
    tensorSections A B V (∑ a ∈ s, x a) y = ∑ a ∈ s, tensorSections A B V (x a) y := by
  unfold tensorSections
  erw [TensorProduct.sum_tmul,map_sum,map_sum]

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k b p i m : ℕ) (hbk : b ≤ k)

theorem fullNegativeWord_basis_sum (V : C.toScheme.Opens)
    (w : fullActiveMixedWords X C f k b p i m)
    (z : Γ(fullRadialWeightPiece C b (m-(fullHighFamily X C f k b).mixedWordWeight
      (fullRadialFamily X C f k b) p i w.1),V))
    (v : Γ((fullRadialFamily X C f k b).wordSource i w.1.2 ⊗
      (fullHighFamily X C f k b).wordSource p w.1.1,V)) :
    let W := (fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w.1
    let d := m-W
    letI := fullRadialWeightFintype b d
    let P := (fullRadialFamily X C f k b).wordSource i w.1.2 ⊗ (fullHighFamily X C f k b).wordSource p w.1.1
    let h : d+W=m := Nat.sub_add_cancel w.2
    (eqToHom (congrArg (fun n => (fullHighFamily X C f k b).coherentDoubleFactor
      (fullRadialFamily X C f k b) p i n) h)).app V
      ((fullWordRadialFactorMap X C f k b p i d hbk w.1).app V
        (tensorSections (fullRadialWeightPiece C b d) P V z v)) =
    ∑ q : weightedMonomials (fun q : Fin b => q.val+1) d,
      (fullNegativeWordMap X C f k b p i m hbk ⟨w,q⟩).app V
        ((fullMixedWordNegativeIso X C f k b p i w.1.1 w.1.2).hom.app V
          ((show Γ(C.toScheme,V) from (fullRadialWeightProjection C b d q).app V z) • v)) := by
  classical
  let F := fullHighFamily X C f k b
  let G := fullRadialFamily X C f k b
  let W := F.mixedWordWeight G p i w.1
  let d := m-W
  letI := fullRadialWeightFintype b d
  let P := G.wordSource i w.1.2 ⊗ F.wordSource p w.1.1
  let Q := fullRadialWeightPiece C b d
  let h : d+W=m := Nat.sub_add_cancel w.2
  let η := eqToHom (congrArg (fun n => F.coherentDoubleFactor G p i n) h)
  let φ := fullWordRadialFactorMap X C f k b p i d hbk w.1
  let Φ := (η.app V).hom.comp (φ.app V).hom
  let r (q : weightedMonomials (fun q : Fin b => q.val+1) d) : Γ(C.toScheme,V) :=
    (fullRadialWeightProjection C b d q).app V z
  have ht : z = ∑ q : weightedMonomials (fun q : Fin b => q.val+1) d,
      (fullRadialWeightInjection C b d q).app V (r q) :=
    biproduct_sections_total (fun _ : weightedMonomials (fun q : Fin b => q.val+1) d =>
      (SheafOfModules.unit C.toScheme.ringCatSheaf : C.toScheme.Modules)) V z
  calc
    _ = Φ (tensorSections Q P V (∑ q, (fullRadialWeightInjection C b d q).app V (r q)) v) :=
      congrArg (fun s => Φ (tensorSections Q P V s v)) ht
    _ = Φ (∑ q, tensorSections Q P V ((fullRadialWeightInjection C b d q).app V (r q)) v) :=
      congrArg Φ (tensorSections_finset_sum_left Q P
        (Finset.univ : Finset (weightedMonomials (fun q : Fin b => q.val+1) d))
        (fun q => (fullRadialWeightInjection C b d q).app V (r q)) v)
    _ = ∑ q, Φ (tensorSections Q P V ((fullRadialWeightInjection C b d q).app V (r q)) v) := map_sum Φ _ _
    _ = _ := Finset.sum_congr rfl (fun q hq =>
      (fullNegativeWordMap_app X C f k b p i m hbk V ⟨w,q⟩ (r q) v).symm)

end
end RationalCurves.JetAlgebra
