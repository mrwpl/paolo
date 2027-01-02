import RationalCurves.JetAlgebra.ConeDoubleFiltration
import RationalCurves.JetAlgebra.HomogeneousWords

/-! The actual high and radial source sheaves and their product words are
identified with A^-1, A^-2 and A^(-p-2i). This gives actual negative-line
word morphisms, not yet an epimorphic family onto the double factors. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

def fullHighSourceNegativeIso (k b : ℕ) (j : highLabels X k b) :
    (fullHighFamily X C f k b).source j ≅ moduleNegativePower (fullCurveLine X C f) 1 :=
  (negative_one_iso _).symm

def fullRadialSourceNegativeIso (k b : ℕ) (j : radialLabels X k b) :
    (fullRadialFamily X C f k b).source j ≅ moduleNegativePower (fullCurveLine X C f) 2 :=
  (negative_two_iso _).symm

def fullHighWordNegativeIso (k b p : ℕ) (a : Fin p → highLabels X k b) :
    (fullHighFamily X C f k b).wordSource p a ≅ moduleNegativePower (fullCurveLine X C f) p :=
  (fullHighFamily X C f k b).wordSourceNegativeIso (fullCurveLine X C f) (fun _ => 1)
    (fullHighSourceNegativeIso X C f k b) p a ≪≫
    eqToIso (congrArg (moduleNegativePower (fullCurveLine X C f)) (by simp))

def fullRadialWordNegativeIso (k b i : ℕ) (a : Fin i → radialLabels X k b) :
    (fullRadialFamily X C f k b).wordSource i a ≅ moduleNegativePower (fullCurveLine X C f) (2*i) :=
  (fullRadialFamily X C f k b).wordSourceNegativeIso (fullCurveLine X C f) (fun _ => 2)
    (fullRadialSourceNegativeIso X C f k b) i a ≪≫
    eqToIso (congrArg (moduleNegativePower (fullCurveLine X C f)) (by simp [Nat.mul_comm]))

def fullMixedWordNegativeIso (k b p i : ℕ)
    (a : Fin p → highLabels X k b) (c : Fin i → radialLabels X k b) :
    (fullRadialFamily X C f k b).wordSource i c ⊗ (fullHighFamily X C f k b).wordSource p a ≅
      moduleNegativePower (fullCurveLine X C f) (p+2*i) :=
  tensorIso (fullRadialWordNegativeIso X C f k b i c) (fullHighWordNegativeIso X C f k b p a) ≪≫
    (negative_add_iso _ (2*i) p).symm ≪≫
    eqToIso (congrArg (moduleNegativePower (fullCurveLine X C f)) (Nat.add_comm _ _))

def fullHighNegativeWordMap (k b p : ℕ) (a : Fin p → highLabels X k b) :
    moduleNegativePower (fullCurveLine X C f) p ⟶
      (fullJetAlgebra X C f k).part ((fullHighFamily X C f k b).wordWeight p a) :=
  (fullHighWordNegativeIso X C f k b p a).inv ≫ (fullHighFamily X C f k b).wordMap p a

theorem fullHighNegativeWordMap_landsIn (k b p : ℕ) (a : Fin p → highLabels X k b) :
    (fullHighFamily X C f k b).LandsIn (fullHighNegativeWordMap X C f k b p a) p :=
  (fullHighFamily X C f k b).landsIn_comp _
    ((fullHighFamily X C f k b).wordMap_landsIn_power p a)

end
end RationalCurves.JetAlgebra
