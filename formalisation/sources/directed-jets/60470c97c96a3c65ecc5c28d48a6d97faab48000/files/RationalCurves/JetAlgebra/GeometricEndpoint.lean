import RationalCurves.JetAlgebra.RationalParametersOnCurveOpen
import RationalCurves.JetAlgebra.GeneralImageOpen

/-! The manuscript's complex-field endpoint, using its actual jet-algebra route.
The open in the actual image is obtained by deleting the proper closed image
of the exceptional locus on C. No existing bend-and-break endpoint is used. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem fullGeneralRationalImage (X : SmoothProjectiveVariety ℂ)
    (C : SmoothProjectiveCurve ℂ) (f : C.toScheme ⟶ X.toScheme)
    [f.IsOver (Spec (CommRingCat.of ℂ))] (hn : ∃ c c', f c ≠ f c')
    (hd : 0 < VectorBundle.degree ((tangentBundle X).pullback (X := C.toVariety) f)) :
    GeneralRationalImage X C f := by
  letI : IsProper (C.toScheme ↘ Spec (CommRingCat.of ℂ)) := C.isProper
  letI : IsProper (f ≫ (X.toScheme ↘ Spec (CommRingCat.of ℂ))) := by
    rw [(inferInstance : f.IsOver (Spec (CommRingCat.of ℂ))).1]
    infer_instance
  letI : IsProper f := IsProper.of_comp f (X.toScheme ↘ Spec (CommRingCat.of ℂ))
  letI : IsIntegral f.image := f.isIntegral_image
  letI : IsProper (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  letI : IsProper f.toImage := IsProper.of_comp f.toImage f.imageι
  obtain ⟨T,hT,hcurves⟩ := fullRational_curves_on_source_open X C f hn hd
  have hTη : genericPoint C.toScheme ∈ T :=
    (genericPoint_specializes hT.choose).mem_open T.isOpen hT.choose_spec
  have hnt : ∃ a b, f.toImage a ≠ f.toImage b := by
    obtain ⟨a,b,hab⟩ := hn
    refine ⟨a,b,fun he => hab ?_⟩
    have ht := congrArg f.imageι he
    change (f.toImage ≫ f.imageι) a = (f.toImage ≫ f.imageι) b at ht
    rwa [f.toImage_imageι] at ht
  obtain ⟨W,hW,hlift⟩ := source_open_to_image_open C.dim_one f.toImage hnt T hTη
  refine ⟨inferInstance,W,⟨hW.choose,hW.choose_spec⟩,fun x hx hxc => ?_⟩
  obtain ⟨c,hc,hceq,hcc⟩ := hlift x hx hxc
  have he : f c = f.imageι x := by
    exact (congrArg (fun g : C.toScheme ⟶ X.toScheme => g c) f.toImage_imageι).symm.trans
      (congrArg f.imageι hceq)
  rw [← he]
  exact hcurves c hc hcc

theorem bendAndBreak_jetAlgebra : BendAndBreakStatement := by
  intro X C f hf D hD hn hd
  apply fullGeneralRationalImage X C f hn
  rwa [anticanonical_degree X C f D hD] at hd

end
end RationalCurves.JetAlgebra
