import RationalCurves.JetAlgebra.NegativeWordMapSections

/-! Weight transport and the actual polynomial reading of a residual
coefficient multiplied by a lifted product word. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι κ : Type}
  [Fintype ι] [Fintype κ] (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ)

theorem mixedPower_cast_ι_app (p i m n : ℕ) (h : m=n) (V : Y.Opens)
    (x : Γ((F.mixedPower G p i m).1,V)) :
    (F.mixedPower G p i n).2.app V
      ((eqToHom (congrArg (fun t => (F.mixedPower G p i t).1) h)).app V x) =
    (eqToHom (congrArg S.part h)).app V ((F.mixedPower G p i m).2.app V x) := by
  cases h
  rfl

theorem mixedToDoubleFactor_cast_app (p i m n : ℕ) (h : m=n) (V : Y.Opens)
    (x : Γ((F.mixedPower G p i m).1,V)) :
    (F.mixedToDoubleFactor G p i n).app V
      ((eqToHom (congrArg (fun t => (F.mixedPower G p i t).1) h)).app V x) =
    (eqToHom (congrArg (fun t => F.coherentDoubleFactor G p i t) h)).app V
      ((F.mixedToDoubleFactor G p i m).app V x) := by
  cases h
  rfl
end HomogeneousFamily

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k : ℕ) (V : C.toScheme.affineOpens)
  {ι κ : Type} [Fintype ι] [Fintype κ]
  (F : HomogeneousFamily (fullJetAlgebra X C f k) ι)
  (G : HomogeneousFamily (fullJetAlgebra X C f k) κ)
  (eF : ∀ j, Γ(F.source j,V.1)) (eG : ∀ j, Γ(G.source j,V.1))
  (p i : ℕ) (w : (Fin p → ι) × (Fin i → κ)) (d : ℕ)

theorem fullMixedWordProduct_read (c : Γ((fullJetAlgebra X C f k).part d,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    let W := F.mixedWordWeight G p i w
    let v := tensorSections (G.wordSource i w.2) (F.wordSource p w.1) V.1
      (G.wordSection V.1 eG i w.2) (F.wordSection V.1 eF p w.1)
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V (d+W)
      ((F.mixedPower G p i (d+W)).2.app V.1
        ((F.mixedScalarAction G p i d W).app V.1
          (tensorSections ((fullJetAlgebra X C f k).part d) (F.mixedPower G p i W).1 V.1 c
            ((F.mixedWordLift G p w.1 i w.2).app V.1 v)))) =
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V d c *
      mixedWord (fullFamilyFrameGenerator X C f k V F eF) (fullFamilyFrameGenerator X C f k V G eG) p i w := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let W := F.mixedWordWeight G p i w
  let v := tensorSections (G.wordSource i w.2) (F.wordSource p w.1) V.1
    (G.wordSection V.1 eG i w.2) (F.wordSection V.1 eF p w.1)
  let js := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V
  have hl := congrArg (fun φ => Hom.app φ V.1 v) (F.mixedWordLift_comp G p w.1 i w.2)
  have hw := (congrArg (js W) hl).trans
    ((fullMixedWordMap_read X C f k V F G eF eG p w.1 i w.2).trans (mul_comm _ _))
  exact (fullMixedScalarAction_read X C f k V F G p i d W c
    ((F.mixedWordLift G p w.1 i w.2).app V.1 v)).trans
      (congrArg (fun z => js d c * z) hw)

theorem fullMixedWordProduct_cast_read (m : ℕ) (h : d+F.mixedWordWeight G p i w=m)
    (c : Γ((fullJetAlgebra X C f k).part d,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    let W := F.mixedWordWeight G p i w
    let v := tensorSections (G.wordSource i w.2) (F.wordSource p w.1) V.1
      (G.wordSection V.1 eG i w.2) (F.wordSection V.1 eF p w.1)
    let y := (F.mixedScalarAction G p i d W).app V.1
      (tensorSections ((fullJetAlgebra X C f k).part d) (F.mixedPower G p i W).1 V.1 c
        ((F.mixedWordLift G p w.1 i w.2).app V.1 v))
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m
      ((F.mixedPower G p i m).2.app V.1
        ((eqToHom (congrArg (fun t => (F.mixedPower G p i t).1) h)).app V.1 y)) =
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V d c *
      mixedWord (fullFamilyFrameGenerator X C f k V F eF) (fullFamilyFrameGenerator X C f k V G eG) p i w := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let W := F.mixedWordWeight G p i w
  let v := tensorSections (G.wordSource i w.2) (F.wordSource p w.1) V.1
    (G.wordSection V.1 eG i w.2) (F.wordSection V.1 eF p w.1)
  let y := (F.mixedScalarAction G p i d W).app V.1
    (tensorSections ((fullJetAlgebra X C f k).part d) (F.mixedPower G p i W).1 V.1 c
      ((F.mixedWordLift G p w.1 i w.2).app V.1 v))
  have hc := F.mixedPower_cast_ι_app G p i (d+W) m h V.1 y
  exact (congrArg (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V m) hc).trans
      ((fullJetSection_cast X C f k V (d+W) m h _).trans
        (fullMixedWordProduct_read X C f k V F G eF eG p i w d c))

end
end RationalCurves.JetAlgebra
