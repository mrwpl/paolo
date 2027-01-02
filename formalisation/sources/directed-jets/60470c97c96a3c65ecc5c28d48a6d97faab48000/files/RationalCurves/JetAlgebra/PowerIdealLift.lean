import RationalCurves.JetAlgebra.HomogeneousPowerCoefficients

/-! The converse affine ideal-power dictionary for the actual recursive
coherent powers. All homogeneous coefficients are lifted through the
canonical jet-section reader and then the previous actual power. -/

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
  (k : ℕ) (V : C.toScheme.affineOpens)
  {ι : Type} [Fintype ι] (F : HomogeneousFamily (fullJetAlgebra X C f k) ι)
  (e : ∀ i, Γ(F.source i,V.1))

theorem fullPowerSection_lift_ideal (p : ℕ) :
    ∀ (m : ℕ) (x : Γ((fullJetAlgebra X C f k).part m,V.1)),
      letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m x ∈
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F e)))^p →
      ∃ y : Γ((F.power p m).1,V.1), (F.power p m).2.app V.1 y = x := by
  classical
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let B := BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let 𝒜 := BasedJetAlgebra.grading (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let g := fullFamilyFrameGenerator X C f k V F e
  let I : Ideal B := Ideal.span (Set.range g)
  let js := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V
  have hg : ∀ i, g i ∈ 𝒜 (F.weight i) := fun i =>
    jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ ((F.arrow i).app V.1 (e i))
  induction p with
  | zero =>
    intro m x hx
    exact ⟨x,rfl⟩
  | succ p ih =>
    intro m x hx
    have hprod : js m x ∈ I^p * I := (pow_succ I p) ▸ hx
    obtain ⟨c,hcI,hc⟩ := homogeneous_ideal_product_coefficients 𝒜 F.weight g hg (I^p)
      (homogeneous_span_pow 𝒜 F.weight g hg p) m (js m x)
      (jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ x) hprod
    have H : ∀ i : F.active m,
        ∃ v : Γ((F.power p (m-F.weight i.1)).1,V.1),
          js (m-F.weight i.1) ((F.power p (m-F.weight i.1)).2.app V.1 v) = (c i : B) := by
      intro i
      obtain ⟨r,hr⟩ := jetLinearPiece.exists_jetSection_eq (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) k V (m-F.weight i.1) (c i : B) (c i).2
      have hrI : js (m-F.weight i.1) r ∈ I^p :=
        Eq.mpr (congrArg (fun z : B => z ∈ I^p) hr) (hcI i)
      obtain ⟨v,hv⟩ := ih (m-F.weight i.1) r hrI
      exact ⟨v,(congrArg (js (m-F.weight i.1)) hv).trans hr⟩
    choose r hr using H
    let v : Γ(biproduct (C := C.toScheme.Modules) (F.powerSources p m),V.1) :=
      ∑ i : F.active m, (biproduct.ι (C := C.toScheme.Modules) (F.powerSources p m) i).app V.1
        (tensorSections (F.source i.1) (F.power p (m-F.weight i.1)).1 V.1 (e i.1) (r i))
    refine ⟨(factorThruImage (F.powerGen p m)).app V.1 v,?_⟩
    apply jetLinearPiece.jetSection_injective _ _ _ _ _ _
    have hfac := congrArg (fun φ => Hom.app φ V.1 v) (image.fac (F.powerGen p m))
    refine (congrArg (js m) hfac).trans ?_
    change (jetLinearPiece.jetSectionLin _ _ _ k V m) ((F.powerGen p m).app V.1 v) = js m x
    dsimp only [v]
    simp only [map_sum,jetLinearPiece.jetSectionLin_apply]
    calc
      _ = ∑ i : F.active m, g i.1 * js (m-F.weight i.1)
          ((F.power p (m-F.weight i.1)).2.app V.1 (r i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact fullPowerProduct_read X C f k V F e p m i (r i)
      _ = ∑ i : F.active m, (c i : B) * g i.1 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hr i,mul_comm]
      _ = js m x := hc.symm

theorem fullPowerSection_iff_ideal (hF : ∀ i, (F.source i).IsQuasicoherent)
    (he : ∀ i, IsFrame (F.source i) V.1 (e i)) (p m : ℕ)
    (x : Γ((fullJetAlgebra X C f k).part m,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (∃ y : Γ((F.power p m).1,V.1), (F.power p m).2.app V.1 y = x) ↔
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m x ∈
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F e)))^p := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  constructor
  · rintro ⟨y,rfl⟩
    exact fullPowerSection_mem_ideal X C f k V F e hF he p m y
  · exact fullPowerSection_lift_ideal X C f k V F e p m x

end
end RationalCurves.JetAlgebra
