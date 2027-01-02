import RationalCurves.JetAlgebra.MixedPowerActions
import RationalCurves.JetAlgebra.DoubleFactor
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.TensorPowIsoSection

/-! Actual mixed multiplication reads as polynomial multiplication.
Coefficients in the actual radial kernel annihilate the actual coherent
double factor, by the manuscript's two-term denominator criterion. -/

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

theorem fullMixedScalarAction_read {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : HomogeneousFamily (fullJetAlgebra X C f k) ι)
    (G : HomogeneousFamily (fullJetAlgebra X C f k) κ)
    (p i d m : ℕ) (x : Γ((fullJetAlgebra X C f k).part d,V.1))
    (y : Γ((F.mixedPower G p i m).1,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V (d+m)
      ((F.mixedPower G p i (d+m)).2.app V.1
        ((F.mixedScalarAction G p i d m).app V.1
          (tensorSections ((fullJetAlgebra X C f k).part d) (F.mixedPower G p i m).1 V.1 x y))) =
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V d x *
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m ((F.mixedPower G p i m).2.app V.1 y) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  have h := congrArg (fun φ => Hom.app φ V.1
      (tensorSections ((fullJetAlgebra X C f k).part d) (F.mixedPower G p i m).1 V.1 x y))
    (F.mixedScalarAction_comp G p i d m)
  have ht := whiskerLeft_app_tensorSections ((fullJetAlgebra X C f k).part d)
    (F.mixedPower G p i m).2 V.1 x y
  have hm := h.trans (congrArg (((fullJetAlgebra X C f k).mul d m).app V.1) ht)
  exact (congrArg (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V (d+m)) hm).trans (fullJetSection_mul X C f k V d m _ _)

theorem fullMixedRadialKernel_annihilates (U : X.toScheme.affineOpens)
    (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
    (b p i d m : ℕ) (hbk : b ≤ k)
    (j : Fin ((fullJetData X).N+1)) (u : Γ(C.toScheme,V.1))
    (hu : u * fullCurveSeedValues X C f U V hf ha j = 1)
    (x : Γ((fullJetAlgebra X C f k).part d,V.1))
    (y : Γ(((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i m).1,V.1))
    (hx : (fullRadialWeightMap X C f k b d).app V.1 x = 0) :
    ((fullHighFamily X C f k b).mixedToDoubleFactor (fullRadialFamily X C f k b) p i (d+m)).app V.1
      (((fullHighFamily X C f k b).mixedScalarAction (fullRadialFamily X C f k b) p i d m).app V.1
        (tensorSections ((fullJetAlgebra X C f k).part d)
          ((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i m).1 V.1 x y)) = 0 := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let F := fullHighFamily X C f k b
  let G := fullRadialFamily X C f k b
  let eF : ∀ j, Γ(F.source j,V.1) := fun _ => fullCurveDualFrame X C f U V hf ha
  let eG : ∀ j, Γ(G.source j,V.1) := fun _ =>
    tensorSections (dual (fullCurveLine X C f)) (dual (fullCurveLine X C f)) V.1
      (fullCurveDualFrame X C f U V hf ha) (fullCurveDualFrame X C f U V hf ha)
  have hF := fullHighFamily_source_quasicoherent X C f k b
  have hG := fullRadialFamily_source_quasicoherent X C f k b
  have heF : ∀ j, IsFrame (F.source j) V.1 (eF j) :=
    fun _ => fullCurveDualFrame_isFrame X C f U V hf ha
  have heG : ∀ j, IsFrame (G.source j) V.1 (eG j) :=
    fun _ => fullRadialSourceFrame_isFrame X C f U V hf ha
  let I := fullAffineHighIdeal X C f U V hf ha k b
  let J := fullAffineRadialIdeal X C f U V hf ha k b
  have hxI := (fullRadialWeightMap_kernel_frame X C f U V hf ha k b d hbk j u hu x).mp hx
  have hyI := fullMixedPowerSection_mem_ideal X C f k V F G eF eG hF hG heF heG p i m y
  apply (fullDoubleFactor_zero_iff_ideal X C f k V F G eF eG hF hG heF heG p i (d+m) _).mpr
  have hm := (doubleStage_annihilation I J p i)
    (Ideal.mul_mem_mul hxI (Ideal.mem_sup_left hyI))
  exact Eq.mpr (congrArg (fun z => z ∈ doubleStage I J p (i+1))
    (fullMixedScalarAction_read X C f k V F G p i d m x y)) hm

end
end RationalCurves.JetAlgebra
