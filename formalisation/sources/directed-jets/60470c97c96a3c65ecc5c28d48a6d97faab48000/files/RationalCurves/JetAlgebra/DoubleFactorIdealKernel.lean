import RationalCurves.JetAlgebra.DoubleFactorSectionKernel

/-! The actual affine double-filtration zero criterion is the manuscript's
I^p J^(i+1) + I^(p+1) denominator, including both summands. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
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

theorem fullDoubleFactor_zero_iff_ideal (hF : ∀ j, (F.source j).IsQuasicoherent)
    (hG : ∀ j, (G.source j).IsQuasicoherent)
    (heF : ∀ j, IsFrame (F.source j) V.1 (eF j))
    (heG : ∀ j, IsFrame (G.source j) V.1 (eG j)) (p i m : ℕ)
    (x : Γ((F.mixedPower G p i m).1,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (F.mixedToDoubleFactor G p i m).app V.1 x = 0 ↔
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m ((F.mixedPower G p i m).2.app V.1 x) ∈
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F eF)))^p *
          (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V G eG)))^(i+1) ⊔
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F eF)))^(p+1) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let B := BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let 𝒜 := BasedJetAlgebra.grading (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let gF := fullFamilyFrameGenerator X C f k V F eF
  let gG := fullFamilyFrameGenerator X C f k V G eG
  let I : Ideal B := Ideal.span (Set.range gF)
  let J : Ideal B := Ideal.span (Set.range gG)
  let js := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V m
  let read : Γ((F.power p m).1,V.1) →+ B :=
    (jetLinearPiece.jetSectionLin _ _ _ k V m).toAddMonoidHom.comp ((F.power p m).2.app V.1).hom
  have hr₀ (y : Γ((F.mixedPower G p i m).1,V.1)) :
      read ((F.mixedToPower G p i m).app V.1 y) = js ((F.mixedPower G p i m).2.app V.1 y) :=
    congrArg js (congrArg (fun φ => Hom.app φ V.1 y) (F.mixedToPower_comp G p i m))
  have hr₁ (y : Γ((F.mixedPower G p (i+1) m).1,V.1)) :
      read ((F.mixedToPower G p (i+1) m).app V.1 y) = js ((F.mixedPower G p (i+1) m).2.app V.1 y) :=
    congrArg js (congrArg (fun φ => Hom.app φ V.1 y) (F.mixedToPower_comp G p (i+1) m))
  have hr₂ (z : Γ((F.power (p+1) m).1,V.1)) :
      read ((F.powerStep p m).app V.1 z) = js ((F.power (p+1) m).2.app V.1 z) :=
    congrArg js (congrArg (fun φ => Hom.app φ V.1 z) (F.powerStep_comp p m))
  constructor
  · intro hx
    obtain ⟨w,z,he⟩ := (F.mixedToDoubleFactor_zero_iff_sections G hF hG V p i m x).mp hx
    have hread : js ((F.mixedPower G p i m).2.app V.1 x) =
        js ((F.mixedPower G p (i+1) m).2.app V.1 w) + js ((F.power (p+1) m).2.app V.1 z) :=
      (hr₀ x).symm.trans ((congrArg read he).trans
        ((map_add read _ _).trans (congrArg₂ (·+·) (hr₁ w) (hr₂ z))))
    have hw := fullMixedPowerSection_mem_ideal X C f k V F G eF eG hF hG heF heG p (i+1) m w
    have hz := fullPowerSection_mem_ideal X C f k V F eF hF heF (p+1) m z
    exact Eq.mpr (congrArg (fun v : B => v ∈ I^p * J^(i+1) ⊔ I^(p+1)) hread)
      (Ideal.add_mem _ (Ideal.mem_sup_left hw) (Ideal.mem_sup_right hz))
  · intro hx
    have hgF : ∀ j, gF j ∈ 𝒜 (F.weight j) := fun j =>
      jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ ((F.arrow j).app V.1 (eF j))
    have hgG : ∀ j, gG j ∈ 𝒜 (G.weight j) := fun j =>
      jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ ((G.arrow j).app V.1 (eG j))
    obtain ⟨a,b,ha,hb,hab⟩ := homogeneous_sup_components 𝒜 (I^p * J^(i+1)) (I^(p+1))
      ((homogeneous_span_pow 𝒜 F.weight gF hgF p).mul (homogeneous_span_pow 𝒜 G.weight gG hgG (i+1)))
      (homogeneous_span_pow 𝒜 F.weight gF hgF (p+1)) m
      (js ((F.mixedPower G p i m).2.app V.1 x))
      (jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ _) hx
    obtain ⟨a',ha'⟩ := jetLinearPiece.exists_jetSection_eq (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) k V m (a : B) a.2
    obtain ⟨b',hb'⟩ := jetLinearPiece.exists_jetSection_eq (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) k V m (b : B) b.2
    obtain ⟨w,hw⟩ := fullMixedPowerSection_lift_ideal X C f k V F G eF eG p (i+1) m a'
      (Eq.mpr (congrArg (fun v : B => v ∈ I^p * J^(i+1)) ha') ha)
    obtain ⟨z,hz⟩ := fullPowerSection_lift_ideal X C f k V F eF (p+1) m b'
      (Eq.mpr (congrArg (fun v : B => v ∈ I^(p+1)) hb') hb)
    have hwread : js ((F.mixedPower G p (i+1) m).2.app V.1 w) = (a : B) :=
      (congrArg js hw).trans ha'
    have hzread : js ((F.power (p+1) m).2.app V.1 z) = (b : B) :=
      (congrArg js hz).trans hb'
    apply (F.mixedToDoubleFactor_zero_iff_sections G hF hG V p i m x).mpr
    refine ⟨w,z,?_⟩
    letI := F.power_mono p m
    apply mono_app_injective (F.power p m).2 V.1
    apply jetLinearPiece.jetSection_injective _ _ _ _ _ _
    exact (hr₀ x).trans (hab.trans
      ((congrArg₂ (·+·) hwread.symm hzread.symm).trans
        ((congrArg₂ (·+·) (hr₁ w).symm (hr₂ z).symm).trans (map_add read _ _).symm)))

end
end RationalCurves.JetAlgebra
