import RationalCurves.JetAlgebra.MixedSections

/-! The actual affine mixed-power dictionary. This compares sections of
the recursive coherent images with I^p J^i, in both directions, and
specialises to the actual high and radial coefficient families. -/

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
  {ι κ : Type} [Fintype ι] [Fintype κ]
  (F : HomogeneousFamily (fullJetAlgebra X C f k) ι)
  (G : HomogeneousFamily (fullJetAlgebra X C f k) κ)
  (eF : ∀ j, Γ(F.source j,V.1)) (eG : ∀ j, Γ(G.source j,V.1))

theorem fullMixedProduct_read (p i m : ℕ) (j : G.active m)
    (r : Γ((F.mixedPower G p i (m-G.weight j.1)).1,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m
      ((F.mixedGen G p i m).app V.1
        ((biproduct.ι (C := C.toScheme.Modules) (F.mixedSources G p i m) j).app V.1
          (tensorSections (G.source j.1) (F.mixedPower G p i (m-G.weight j.1)).1 V.1 (eG j.1) r))) =
      fullFamilyFrameGenerator X C f k V G eG j.1 *
        jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
          (fullConeSection_over X C f) k V (m-G.weight j.1)
          ((F.mixedPower G p i (m-G.weight j.1)).2.app V.1 r) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  have h := F.mixedGen_app_tensor G p i m j V.1 (eG j.1) r
  have hr := congrArg (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V m) h
  rw [fullJetSection_cast X C f k V _ _ (Nat.add_sub_of_le j.2),fullJetSection_mul] at hr
  exact hr

theorem fullMixedPowerSection_mem_ideal (hF : ∀ j, (F.source j).IsQuasicoherent)
    (hG : ∀ j, (G.source j).IsQuasicoherent)
    (heF : ∀ j, IsFrame (F.source j) V.1 (eF j))
    (heG : ∀ j, IsFrame (G.source j) V.1 (eG j)) (p i : ℕ) :
    ∀ (m : ℕ) (x : Γ((F.mixedPower G p i m).1,V.1)),
      letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m ((F.mixedPower G p i m).2.app V.1 x) ∈
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F eF)))^p *
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V G eG)))^i := by
  classical
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let B := BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let I : Ideal B := Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F eF))
  let J : Ideal B := Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V G eG))
  let js := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V
  induction i with
  | zero =>
    intro m x
    have hz : I^p * J^0 = I^p := by rw [pow_zero,mul_one]
    exact hz.symm ▸ (fullPowerSection_mem_ideal X C f k V F eF hF heF p m x)
  | succ i ih =>
    intro m x
    obtain ⟨r,hr⟩ := F.mixed_sections_decompose G hF hG V eG heG p i m x
    have hjs := congrArg (jetLinearPiece.jetSectionLin (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m) hr
    simp only [map_sum,jetLinearPiece.jetSectionLin_apply] at hjs
    rw [hjs]
    apply Ideal.sum_mem
    intro j hj
    rw [fullMixedProduct_read]
    have hmem : fullFamilyFrameGenerator X C f k V G eG j.1 *
        js (m-G.weight j.1) ((F.mixedPower G p i (m-G.weight j.1)).2.app V.1 (r j)) ∈ J * (I^p * J^i) :=
      Ideal.mul_mem_mul (Ideal.subset_span ⟨j.1,rfl⟩) (ih _ (r j))
    have heq : J * (I^p * J^i) = I^p * J^(i+1) :=
      (mul_left_comm J (I^p) (J^i)).trans
        (congrArg (fun L : Ideal B => I^p * L) (pow_succ' J i).symm)
    exact heq ▸ hmem

theorem fullMixedPowerSection_lift_ideal (p i : ℕ) :
    ∀ (m : ℕ) (x : Γ((fullJetAlgebra X C f k).part m,V.1)),
      letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m x ∈
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F eF)))^p *
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V G eG)))^i →
      ∃ y : Γ((F.mixedPower G p i m).1,V.1), (F.mixedPower G p i m).2.app V.1 y = x := by
  classical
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
    (fullConeSection_over X C f) k V
  have hgF : ∀ j, gF j ∈ 𝒜 (F.weight j) := fun j =>
    jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ ((F.arrow j).app V.1 (eF j))
  have hgG : ∀ j, gG j ∈ 𝒜 (G.weight j) := fun j =>
    jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ ((G.arrow j).app V.1 (eG j))
  induction i with
  | zero =>
    intro m x hx
    have hz : I^p * J^0 = I^p := by rw [pow_zero,mul_one]
    exact fullPowerSection_lift_ideal X C f k V F eF p m x
      (Eq.mp (congrArg (fun N : Ideal B => js m x ∈ N) hz) hx)
  | succ i ih =>
    intro m x hx
    have heq : I^p * J^(i+1) = (I^p * J^i) * J :=
      (congrArg (fun L : Ideal B => I^p * L) (pow_succ J i)).trans
        (mul_assoc (I^p) (J^i) J).symm
    have hprod : js m x ∈ (I^p * J^i) * J :=
      Eq.mp (congrArg (fun N : Ideal B => js m x ∈ N) heq) hx
    obtain ⟨c,hcI,hc⟩ := homogeneous_ideal_product_coefficients 𝒜 G.weight gG hgG (I^p * J^i)
      ((homogeneous_span_pow 𝒜 F.weight gF hgF p).mul (homogeneous_span_pow 𝒜 G.weight gG hgG i))
      m (js m x) (jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ x) hprod
    have H : ∀ j : G.active m,
        ∃ v : Γ((F.mixedPower G p i (m-G.weight j.1)).1,V.1),
          js (m-G.weight j.1) ((F.mixedPower G p i (m-G.weight j.1)).2.app V.1 v) = (c j : B) := by
      intro j
      obtain ⟨r,hr⟩ := jetLinearPiece.exists_jetSection_eq (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) k V (m-G.weight j.1) (c j : B) (c j).2
      have hrI : js (m-G.weight j.1) r ∈ I^p * J^i :=
        Eq.mpr (congrArg (fun z : B => z ∈ I^p * J^i) hr) (hcI j)
      obtain ⟨v,hv⟩ := ih (m-G.weight j.1) r hrI
      exact ⟨v,(congrArg (js (m-G.weight j.1)) hv).trans hr⟩
    choose r hr using H
    let v : Γ(biproduct (C := C.toScheme.Modules) (F.mixedSources G p i m),V.1) :=
      ∑ j : G.active m, (biproduct.ι (C := C.toScheme.Modules) (F.mixedSources G p i m) j).app V.1
        (tensorSections (G.source j.1) (F.mixedPower G p i (m-G.weight j.1)).1 V.1 (eG j.1) (r j))
    refine ⟨(factorThruImage (F.mixedGen G p i m)).app V.1 v,?_⟩
    apply jetLinearPiece.jetSection_injective _ _ _ _ _ _
    have hfac := congrArg (fun φ => Hom.app φ V.1 v) (image.fac (F.mixedGen G p i m))
    refine (congrArg (js m) hfac).trans ?_
    change (jetLinearPiece.jetSectionLin _ _ _ k V m) ((F.mixedGen G p i m).app V.1 v) = js m x
    dsimp only [v]
    simp only [map_sum,jetLinearPiece.jetSectionLin_apply]
    calc
      _ = ∑ j : G.active m, gG j.1 * js (m-G.weight j.1)
          ((F.mixedPower G p i (m-G.weight j.1)).2.app V.1 (r j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact fullMixedProduct_read X C f k V F G eG p i m j (r j)
      _ = ∑ j : G.active m, (c j : B) * gG j.1 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hr j,mul_comm]
      _ = js m x := hc.symm

theorem fullMixedPowerSection_iff_ideal (hF : ∀ j, (F.source j).IsQuasicoherent)
    (hG : ∀ j, (G.source j).IsQuasicoherent)
    (heF : ∀ j, IsFrame (F.source j) V.1 (eF j))
    (heG : ∀ j, IsFrame (G.source j) V.1 (eG j)) (p i m : ℕ)
    (x : Γ((fullJetAlgebra X C f k).part m,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (∃ y : Γ((F.mixedPower G p i m).1,V.1), (F.mixedPower G p i m).2.app V.1 y = x) ↔
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m x ∈
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F eF)))^p *
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V G eG)))^i := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  constructor
  · rintro ⟨y,rfl⟩
    exact fullMixedPowerSection_mem_ideal X C f k V F G eF eG hF hG heF heG p i m y
  · exact fullMixedPowerSection_lift_ideal X C f k V F G eF eG p i m x

omit F G eF eG in
theorem fullHighRadialMixedSection_iff (U : X.toScheme.affineOpens)
    (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
    (b p i m : ℕ) (x : Γ((fullJetAlgebra X C f k).part m,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (∃ y : Γ(((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i m).1,V.1),
      ((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i m).2.app V.1 y = x) ↔
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m x ∈
        (fullAffineHighIdeal X C f U V hf ha k b)^p * (fullAffineRadialIdeal X C f U V hf ha k b)^i :=
  fullMixedPowerSection_iff_ideal X C f k V (fullHighFamily X C f k b) (fullRadialFamily X C f k b)
    (fun _ => fullCurveDualFrame X C f U V hf ha)
    (fun _ => tensorSections (dual (fullCurveLine X C f)) (dual (fullCurveLine X C f)) V.1
      (fullCurveDualFrame X C f U V hf ha) (fullCurveDualFrame X C f U V hf ha))
    (fullHighFamily_source_quasicoherent X C f k b) (fullRadialFamily_source_quasicoherent X C f k b)
    (fun _ => fullCurveDualFrame_isFrame X C f U V hf ha)
    (fun _ => fullRadialSourceFrame_isFrame X C f U V hf ha) p i m x

end
end RationalCurves.JetAlgebra
