import RationalCurves.JetAlgebra.PowerSections

/-! Actual sections of the high/radial coherent power pieces read into
the corresponding polynomial ideal powers. The converse is separate. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k : ℕ) (V : C.toScheme.affineOpens)
  {ι : Type} [Fintype ι] (F : HomogeneousFamily (fullJetAlgebra X C f k) ι)
  (e : ∀ i, Γ(F.source i,V.1))

def fullFamilyFrameGenerator (i : ι) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) V.1) k :=
  jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V (F.weight i) ((F.arrow i).app V.1 (e i))

theorem fullPowerProduct_read (p m : ℕ) (i : F.active m)
    (r : Γ((F.power p (m-F.weight i.1)).1,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m
      ((F.powerGen p m).app V.1
        ((biproduct.ι (C := C.toScheme.Modules) (F.powerSources p m) i).app V.1
          (tensorSections (F.source i.1) (F.power p (m-F.weight i.1)).1 V.1 (e i.1) r))) =
      fullFamilyFrameGenerator X C f k V F e i.1 *
        jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
          (fullConeSection_over X C f) k V (m-F.weight i.1)
          ((F.power p (m-F.weight i.1)).2.app V.1 r) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  have h := F.powerGen_app_tensor p m i V.1 (e i.1) r
  have hr := congrArg (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V m) h
  rw [fullJetSection_cast X C f k V _ _ (Nat.add_sub_of_le i.2),fullJetSection_mul] at hr
  exact hr

theorem fullPowerSection_mem_ideal (hF : ∀ i, (F.source i).IsQuasicoherent)
    (he : ∀ i, IsFrame (F.source i) V.1 (e i)) (p : ℕ) :
    ∀ (m : ℕ) (x : Γ((F.power p m).1,V.1)),
      letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m ((F.power p m).2.app V.1 x) ∈
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F e)))^p := by
  classical
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let B := BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let I : Ideal B := Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F e))
  let js := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V
  induction p with
  | zero =>
    intro m x
    have hz : I^0 = (⊤ : Ideal B) := (pow_zero I).trans Ideal.one_eq_top
    exact hz.symm ▸ (show js m ((F.power 0 m).2.app V.1 x) ∈ (⊤ : Ideal B) from trivial)
  | succ p ih =>
    intro m x
    obtain ⟨r,hr⟩ := F.power_sections_decompose hF V e he p m x
    have hjs := congrArg (jetLinearPiece.jetSectionLin (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m) hr
    simp only [map_sum,jetLinearPiece.jetSectionLin_apply] at hjs
    rw [hjs]
    apply Ideal.sum_mem
    intro i hi
    rw [fullPowerProduct_read]
    have hmem : fullFamilyFrameGenerator X C f k V F e i.1 *
        js (m-F.weight i.1) ((F.power p (m-F.weight i.1)).2.app V.1 (r i)) ∈ I * I^p :=
      Ideal.mul_mem_mul (Ideal.subset_span ⟨i.1,rfl⟩) (ih _ (r i))
    exact (pow_succ' I p).symm ▸ hmem

omit F e in
theorem fullHighPower_sections_mem (U : X.toScheme.affineOpens)
    (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
    (b p m : ℕ) (x : Γ((fullHighPower X C f k b p m).1,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m ((fullHighPower X C f k b p m).2.app V.1 x) ∈
      (fullAffineHighIdeal X C f U V hf ha k b)^p :=
  fullPowerSection_mem_ideal X C f k V (fullHighFamily X C f k b)
    (fun _ => fullCurveDualFrame X C f U V hf ha)
    (fullHighFamily_source_quasicoherent X C f k b)
    (fun _ => fullCurveDualFrame_isFrame X C f U V hf ha) p m x

omit F e in
theorem fullRadialPower_sections_mem (U : X.toScheme.affineOpens)
    (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
    (b p m : ℕ) (x : Γ((fullRadialPower X C f k b p m).1,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m ((fullRadialPower X C f k b p m).2.app V.1 x) ∈
      (fullAffineRadialIdeal X C f U V hf ha k b)^p :=
  fullPowerSection_mem_ideal X C f k V (fullRadialFamily X C f k b)
    (fun _ => tensorSections (dual (fullCurveLine X C f)) (dual (fullCurveLine X C f)) V.1
      (fullCurveDualFrame X C f U V hf ha) (fullCurveDualFrame X C f U V hf ha))
    (fullRadialFamily_source_quasicoherent X C f k b)
    (fun _ => fullRadialSourceFrame_isFrame X C f U V hf ha) p m x

end
end RationalCurves.JetAlgebra
