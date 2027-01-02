import RationalCurves.JetAlgebra.RelationKernelLift
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.Stacks01cmTensorHom
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.TensorSectionsBilinear

/-! The actual high/radial presentation maps to zero in the radial quotient.
Vanishing is checked on the proved unit-entry cover and on native tensor
section generators; separatedness then gives the global equality. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem section_zero_of_locally_zero {Y : Scheme.{u}} {M : Y.Modules}
    {W : Y.Opens} (s : Γ(M,W))
    (h : ∀ c : Y, c ∈ W → ∃ (V : Y.Opens) (hVW : V ≤ W), c ∈ V ∧ M.res hVW s = 0) :
    s = 0 := by
  classical
  choose V hVW hcV hz using (fun c : W => h c c.2)
  let Sh : TopCat.Sheaf AddCommGrpCat.{u} Y := ⟨M.val.presheaf,M.isSheaf⟩
  refine Sh.eq_of_locally_eq' V W (fun c => homOfLE (hVW c)) ?_ s 0 (fun c => ?_)
  · intro c hc
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨c,hc⟩,hcV ⟨c,hc⟩⟩
  · change M.res (hVW c) s = M.res (hVW c) 0
    exact (hz c).trans (map_zero _).symm

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b m : ℕ)

theorem fullRelationProduct_zero (hbk : b ≤ k)
    (j : Fin ((fullJetData X).N+1)) (u : Γ(C.toScheme,V.1))
    (hu : u * fullCurveSeedValues X C f U V hf ha j = 1)
    (i : (fullRelationFamily X C f k b).active m)
    (r : Γ((fullJetAlgebra X C f k).part (m-(fullRelationFamily X C f k b).weight i.1),V.1)) :
    (fullRadialWeightMap X C f k b m).app V.1
      (((fullRelationFamily X C f k b).powerGen 0 m).app V.1
        ((biproduct.ι (C := C.toScheme.Modules) ((fullRelationFamily X C f k b).zeroPowerSources m) i).app V.1
          (tensorSections ((fullRelationFamily X C f k b).source i.1)
            ((fullJetAlgebra X C f k).part (m-(fullRelationFamily X C f k b).weight i.1)) V.1
            (fullRelationFrame X C f U V hf ha k b i.1) r))) = 0 := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  apply (fullRadialWeightMap_kernel_frame X C f U V hf ha k b m hbk j u hu _).mpr
  rw [fullRelationProduct_read,fullAffineRelationIdeal_eq_span]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.1,rfl⟩)

omit U V hf ha in
theorem fullRelationPresentation_zero (hbk : b ≤ k) :
    (fullRelationFamily X C f k b).powerGen 0 m ≫ fullRadialWeightMap X C f k b m = 0 := by
  classical
  let F := fullRelationFamily X C f k b
  apply biproduct.hom_ext'
  intro i
  rw [comp_zero]
  let φ : F.source i.1 ⊗ (fullJetAlgebra X C f k).part (m-F.weight i.1) ⟶
      fullRadialWeightPiece C b m :=
    biproduct.ι (C := C.toScheme.Modules) (F.zeroPowerSources m) i ≫
      F.powerGen 0 m ≫ fullRadialWeightMap X C f k b m
  change φ = 0
  apply tensorObj_hom_ext
  intro W s t
  change φ.app W (tensorSections _ _ W s t) = 0
  apply section_zero_of_locally_zero
  intro c hc
  obtain ⟨U,V,hf,hVW,hcV,a,ha,j,hj⟩ := fullSeed_unit_charts_le X C f W c hc
  refine ⟨V.1,hVW,hcV,?_⟩
  have hn := app_res' φ hVW (tensorSections _ _ W s t)
  change φ.app V.1 ((F.source i.1 ⊗ (fullJetAlgebra X C f k).part (m-F.weight i.1)).res hVW
    (tensorSections _ _ W s t)) = (fullRadialWeightPiece C b m).res hVW
      (φ.app W (tensorSections _ _ W s t)) at hn
  rw [← hn]
  refine (congrArg (fun z => φ.app V.1 z)
    (tensorSections_restrict (F.source i.1) ((fullJetAlgebra X C f k).part (m-F.weight i.1))
      (homOfLE hVW) s t)).trans ?_
  let sV : Γ(F.source i.1,V.1) := (F.source i.1).res hVW s
  let tV : Γ((fullJetAlgebra X C f k).part (m-F.weight i.1),V.1) :=
    ((fullJetAlgebra X C f k).part (m-F.weight i.1)).res hVW t
  change φ.app V.1 (tensorSections _ _ V.1 sV tV) = 0
  have he := fullRelationFrame_isFrame X C f U V hf ha k b i.1
  rw [← he.coord_smul_frame le_rfl sV,res_self,
    tensorSections_smul_left _ _ _ _ _ _ _ rfl,Hom.app_smul]
  have hz : φ.app V.1 (tensorSections _ _ V.1
      (fullRelationFrame X C f U V hf ha k b i.1) tV) = 0 :=
    fullRelationProduct_zero X C f U V hf ha k b m hbk j 1 (by rw [hj,one_mul]) i tV
  rw [hz,smul_zero]

end
end RationalCurves.JetAlgebra
