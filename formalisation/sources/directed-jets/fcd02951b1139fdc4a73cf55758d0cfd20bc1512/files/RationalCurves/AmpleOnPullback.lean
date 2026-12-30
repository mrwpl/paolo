import RationalCurves.TwistOnAtlas
import RationalCurves.ProjOverCurve
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.Stacks0c4k_RelativelyAmpleLocal
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.IsAmpleOfIso

/-! Transport ampleness across the chart isomorphism, then to all
affine opens of the base. The absolute argument uses sections
of degree d, without a degree-one generation hypothesis. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace RationalCurves.WeightedAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {X : Scheme.{u}} {S : X.GradedAffineAlgebra} {σ : Type u} {w : σ → ℕ}
  (P : S.WeightedPolynomialAtlas w) (hw : ∀ i, 0 < w i) (i : P.I)

open Scheme.Modules
variable {T : X.GradedQCAlgebra} (Q : T.toGradedAffineAlgebra.WeightedPolynomialAtlas w)
  [Finite σ] (d : ℕ) (hd : ∀ j, w j ∣ d) (h : 0 < d)

theorem ample_pull_chart (j : Q.I) :
    letI := twist_line Q d hd h
    IsAmple ((Scheme.Modules.pullback
      ((Scheme.relativeProj T).hom ⁻¹ᵁ (affine Q j).1).ι).obj (Scheme.relativeProj.twist T d)) := by
  have := twist_line Q d hd h
  let V := affine Q j
  have hl : (Proj.twist (T.sectionsGrading V.1) d).IsLineBundle := tw_line Q j d hd h
  have ha : IsAmple (Proj.twist (T.sectionsGrading V.1) d) := chart_ample Q j d hd h
  have hg := IsAmple.pullback_of_isIso (Scheme.relativeProj.affineIso T V).hom _ ha
  have hr : IsAmple ((Scheme.relativeProj.twist T d).restrict
      ((Scheme.relativeProj T).hom ⁻¹ᵁ V.1).ι) :=
    IsAmple.of_iso (Scheme.relativeProj.twistAffineIso T V d).symm hg
  exact IsAmple.of_iso ((restrictFunctorIsoPullback
    ((Scheme.relativeProj T).hom ⁻¹ᵁ V.1).ι).app (Scheme.relativeProj.twist T d)) hr

include hw in
theorem ample_pull (V : X.affineOpens) :
    letI := twist_line Q d hd h
    IsAmple ((Scheme.Modules.pullback
      ((Scheme.relativeProj T).hom ⁻¹ᵁ V.1).ι).obj (Scheme.relativeProj.twist T d)) := by
  have := twist_line Q d hd h
  have : IsProper (Scheme.relativeProj T).hom := proper Q hw
  refine isAmple_pullback_preimage_of_isAmple_on_affine_cover
    (Scheme.relativeProj T).hom (Scheme.relativeProj.twist T d) (Set.range (affine Q)) ?_ ?_ V
  · apply le_antisymm _ le_top
    intro x _
    obtain ⟨j,hx⟩ := Q.covers x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨affine Q j,
      TopologicalSpace.Opens.mem_iSup.mpr ⟨Set.mem_range_self j,hx⟩⟩
  · rintro _ ⟨j,rfl⟩
    exact ample_pull_chart Q d hd h j

end
end RationalCurves.WeightedAtlas
