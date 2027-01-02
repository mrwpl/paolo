import RationalCurves.JetAlgebra.MixedWordCoefficients
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.MonoidalPowToUnit

/-! The finite global negative-line presentation suggested by the actual
radial quotient action. Epimorphism is a separate assertion. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K : Type u} [Field K]

def fullRadialWeightInjection (C : SmoothProjectiveCurve K) (b m : ℕ)
    (q : weightedMonomials (fun q : Fin b => q.val+1) m) :
    (𝟙_ C.toScheme.Modules) ⟶ fullRadialWeightPiece C b m :=
  letI := fullRadialWeightFintype b m
  biproduct.ι (C := C.toScheme.Modules)
    (fun _ : weightedMonomials (fun q : Fin b => q.val+1) m =>
      (SheafOfModules.unit C.toScheme.ringCatSheaf : C.toScheme.Modules)) q

variable (X : SmoothProjectiveVariety K) (C : SmoothProjectiveCurve K)
  (f : C.toScheme ⟶ X.toScheme)

abbrev fullActiveMixedWords (k b p i m : ℕ) :=
  {w : (Fin p → highLabels X k b) × (Fin i → radialLabels X k b) //
    (fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w ≤ m}

def fullNegativeWordLabels (k b p i m : ℕ) :=
  Σ w : fullActiveMixedWords X C f k b p i m,
    weightedMonomials (fun q : Fin b => q.val+1)
      (m-(fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w.1)

instance fullNegativeWordLabelsFintype (k b p i m : ℕ) : Fintype (fullNegativeWordLabels X C f k b p i m) := by
  classical
  letI : ∀ w : fullActiveMixedWords X C f k b p i m,
      Fintype (weightedMonomials (fun q : Fin b => q.val+1)
        (m-(fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w.1)) :=
    fun w => fullRadialWeightFintype b _
  exact inferInstanceAs (Fintype (Σ w : fullActiveMixedWords X C f k b p i m,
    weightedMonomials (fun q : Fin b => q.val+1)
      (m-(fullHighFamily X C f k b).mixedWordWeight (fullRadialFamily X C f k b) p i w.1)))

def fullNegativeWordMap (k b p i m : ℕ) (hbk : b ≤ k)
    (z : fullNegativeWordLabels X C f k b p i m) :
    moduleNegativePower (fullCurveLine X C f) (p+2*i) ⟶
      (fullHighFamily X C f k b).coherentDoubleFactor (fullRadialFamily X C f k b) p i m := by
  let F := fullHighFamily X C f k b
  let G := fullRadialFamily X C f k b
  let w := z.1.1
  let W := F.mixedWordWeight G p i w
  let d := m-W
  let P := G.wordSource i w.2 ⊗ F.wordSource p w.1
  have h : d+W=m := Nat.sub_add_cancel z.1.2
  exact (fullMixedWordNegativeIso X C f k b p i w.1 w.2).inv ≫ (λ_ P).inv ≫
    (fullRadialWeightInjection C b d z.2 ⊗ₘ 𝟙 P) ≫
    (fullRadialWeightPiece C b d ◁ F.mixedWordLift G p w.1 i w.2) ≫
    fullMixedRadialAction X C f k b p i d W hbk ≫
    eqToHom (congrArg (fun n => F.coherentDoubleFactor G p i n) h)

def fullNegativeWordPresentation (k b p i m : ℕ) (hbk : b ≤ k) :
    biproduct (C := C.toScheme.Modules) (fun _ : fullNegativeWordLabels X C f k b p i m =>
      moduleNegativePower (fullCurveLine X C f) (p+2*i)) ⟶
      (fullHighFamily X C f k b).coherentDoubleFactor (fullRadialFamily X C f k b) p i m :=
  biproduct.desc (C := C.toScheme.Modules) (fullNegativeWordMap X C f k b p i m hbk)

end
end RationalCurves.JetAlgebra
