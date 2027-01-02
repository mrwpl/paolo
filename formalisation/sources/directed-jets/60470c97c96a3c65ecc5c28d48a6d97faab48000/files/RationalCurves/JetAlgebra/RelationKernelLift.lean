import RationalCurves.JetAlgebra.RelationProductRead
import RationalCurves.JetAlgebra.HomogeneousIdealCoefficients

/-! Actual local lifting of the radial kernel through the high/radial
sheaf presentation. Homogeneous coefficients are obtained by graded
projection, then lifted through the canonical jet-section identification. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b m : ℕ)

theorem fullRelationKernel_local_lift (hbk : b ≤ k)
    (j : Fin ((fullJetData X).N+1)) (u : Γ(C.toScheme,V.1))
    (hu : u * fullCurveSeedValues X C f U V hf ha j = 1)
    (x : Γ((fullJetAlgebra X C f k).part m,V.1))
    (hx : (fullRadialWeightMap X C f k b m).app V.1 x = 0) :
    ∃ v : Γ(biproduct (C := C.toScheme.Modules)
        ((fullRelationFamily X C f k b).zeroPowerSources m),V.1),
      ((fullRelationFamily X C f k b).powerGen 0 m).app V.1 v = x := by
  classical
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let F := fullRelationFamily X C f k b
  let B := BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let 𝒜 := BasedJetAlgebra.grading (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let g := fullRelationFrameGenerator X C f U V hf ha k b
  let js := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V
  have hI := (fullRadialWeightMap_kernel_frame X C f U V hf ha k b m hbk j u hu x).mp hx
  rw [fullAffineRelationIdeal_eq_span] at hI
  obtain ⟨c,hc⟩ := homogeneous_ideal_active_coefficients 𝒜 F.weight g
    (fullRelationFrameGenerator_mem_grading X C f U V hf ha k b) m (js m x)
    (jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ x) hI
  have hlift : ∀ i : F.active m,
      ∃ r : Γ((fullJetAlgebra X C f k).part (m-F.weight i.1),V.1),
        js (m-F.weight i.1) r = (c i : B) := fun i =>
    jetLinearPiece.exists_jetSection_eq _ _ _ _ _ _ (c i : B) (c i).2
  choose r hr using hlift
  let v : Γ(biproduct (C := C.toScheme.Modules) (F.zeroPowerSources m),V.1) :=
    ∑ i : F.active m, (biproduct.ι (C := C.toScheme.Modules) (F.zeroPowerSources m) i).app V.1
      (tensorSections (F.source i.1) ((fullJetAlgebra X C f k).part (m-F.weight i.1)) V.1
        (fullRelationFrame X C f U V hf ha k b i.1) (r i))
  refine ⟨v,?_⟩
  apply jetLinearPiece.jetSection_injective _ _ _ _ _ _
  change (jetLinearPiece.jetSectionLin _ _ _ k V m) ((F.powerGen 0 m).app V.1 v) = js m x
  dsimp only [v]
  simp only [map_sum,jetLinearPiece.jetSectionLin_apply]
  change (∑ i : F.active m, js m ((F.powerGen 0 m).app V.1
    ((biproduct.ι (C := C.toScheme.Modules) (F.zeroPowerSources m) i).app V.1
      (tensorSections (F.source i.1) ((fullJetAlgebra X C f k).part (m-F.weight i.1)) V.1
        (fullRelationFrame X C f U V hf ha k b i.1) (r i))))) = js m x
  calc
    _ = ∑ i : F.active m, g i.1 * js (m-F.weight i.1) (r i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact fullRelationProduct_read X C f U V hf ha k b m i (r i)
    _ = ∑ i : F.active m, (c i : B) * g i.1 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hr i,mul_comm]
    _ = js m x := hc.symm

end
end RationalCurves.JetAlgebra
