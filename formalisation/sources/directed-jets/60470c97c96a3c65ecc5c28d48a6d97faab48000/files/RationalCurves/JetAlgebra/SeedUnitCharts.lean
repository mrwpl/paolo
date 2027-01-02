import RationalCurves.JetAlgebra.SeedEvaluationComparison
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.GammaStarComponent

/-! Affine charts with an actual seed coordinate equal to one. The frame is
chosen from a nonvanishing homogeneous coordinate of the fixed embedding. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem fullCurveSeedValues_one (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
    (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
    (j : Fin ((fullJetData X).N+1))
    (ha0 : a = (fullConeLine X).res le_top (Cone.coordinate (fullJetData X).e j)) :
    fullCurveSeedValues X C f U V hf ha j = 1 := by
  let L := fullCurveLine X C f
  let e : Γ(L,V.1) := pullbackSectionsOn f (fullConeLine X) U.1 V.1 hf a
  have he : IsFrame L V.1 e := (isFrame_unitSec_pullback f (fullConeLine X) ha).restrict hf
  have hs : L.res le_top (fullSeedCoordinate X C f j) = e := by
    dsimp only [fullSeedCoordinate]
    rw [Cone.top_restrict]
    rw [← ha0]
  have h := fullSeedCoordinate_frame X C f U V hf ha j
  apply (he V.1 le_rfl).injective
  erw [res_self]
  change fullCurveSeedValues X C f U V hf ha j • e = (1 : Γ(C.toScheme,V.1)) • e
  rw [one_smul]
  exact h.symm.trans hs

theorem fullSeed_unit_charts (c : C.toScheme) :
    ∃ (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
      (hf : V.1 ≤ f ⁻¹ᵁ U.1), c ∈ V.1 ∧
      ∃ (a : Γ(fullConeLine X,U.1)) (ha : IsFrame (fullConeLine X) U.1 a)
        (j : Fin ((fullJetData X).N+1)), fullCurveSeedValues X C f U V hf ha j = 1 := by
  obtain ⟨j,hj⟩ := Cone.coordinates_nonzero (fullJetData X).e (f c)
  have hx : f c ∈ (fullConeLine X).nonvanishingLocus (Cone.coordinate (fullJetData X).e j) :=
    (mem_nonvanishingLocus _ _ _).mpr hj
  obtain ⟨U,hU,hxU,hUN⟩ := exists_isAffineOpen_mem_and_subset hx
  let a : Γ(fullConeLine X,U) := (fullConeLine X).res le_top (Cone.coordinate (fullJetData X).e j)
  have ha : IsFrame (fullConeLine X) U a :=
    isFrame_res_of_le_nonvanishingLocus (fullConeLine X) (Cone.coordinate (fullJetData X).e j) hUN
  obtain ⟨V,hV,hcV,hf⟩ := exists_isAffineOpen_mem_and_subset (show c ∈ f ⁻¹ᵁ U from hxU)
  refine ⟨⟨U,hU⟩,⟨V,hV⟩,hf,hcV,a,ha,j,?_⟩
  exact fullCurveSeedValues_one X C f ⟨U,hU⟩ ⟨V,hV⟩ hf ha j rfl

end
end RationalCurves.JetAlgebra
