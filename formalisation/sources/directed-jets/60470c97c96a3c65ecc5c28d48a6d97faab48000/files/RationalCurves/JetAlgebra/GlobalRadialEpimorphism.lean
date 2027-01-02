import RationalCurves.JetAlgebra.RadialWeightSurjectivity
import MiyaokaMori.AlgebraicGeometry.Modules.Basic.ModulesExactIffLocallyLift

/-! Local unit-entry charts inside any requested open give the actual global
radial weight epimorphism. The coherent generated-power kernel dictionary
is not inferred merely from this epimorphism. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem fullSeed_unit_charts_le (B : C.toScheme.Opens) (c : C.toScheme) (hc : c ∈ B) :
    ∃ (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
      (hf : V.1 ≤ f ⁻¹ᵁ U.1), V.1 ≤ B ∧ c ∈ V.1 ∧
      ∃ (a : Γ(fullConeLine X,U.1)) (ha : IsFrame (fullConeLine X) U.1 a)
        (j : Fin ((fullJetData X).N+1)), fullCurveSeedValues X C f U V hf ha j = 1 := by
  obtain ⟨j,hj⟩ := Cone.coordinates_nonzero (fullJetData X).e (f c)
  have hx : f c ∈ (fullConeLine X).nonvanishingLocus (Cone.coordinate (fullJetData X).e j) :=
    (mem_nonvanishingLocus _ _ _).mpr hj
  obtain ⟨U,hU,hxU,hUN⟩ := exists_isAffineOpen_mem_and_subset hx
  let a : Γ(fullConeLine X,U) := (fullConeLine X).res le_top (Cone.coordinate (fullJetData X).e j)
  have ha : IsFrame (fullConeLine X) U a :=
    isFrame_res_of_le_nonvanishingLocus (fullConeLine X) (Cone.coordinate (fullJetData X).e j) hUN
  obtain ⟨V,hV,hcV,hVB⟩ := exists_isAffineOpen_mem_and_subset
    (show c ∈ f ⁻¹ᵁ U ⊓ B from ⟨hxU,hc⟩)
  have hf : V ≤ f ⁻¹ᵁ U := hVB.trans inf_le_left
  refine ⟨⟨U,hU⟩,⟨V,hV⟩,hf,hVB.trans inf_le_right,hcV,a,ha,j,?_⟩
  exact fullCurveSeedValues_one X C f ⟨U,hU⟩ ⟨V,hV⟩ hf ha j rfl

theorem fullRadialWeightMap_epi (k b m : ℕ) (hbk : b ≤ k) :
    Epi (fullRadialWeightMap X C f k b m) := by
  rw [epi_iff_locally_surjective_sections]
  intro B y c hc
  obtain ⟨U,V,hf,hVB,hcV,a,ha,j,hj⟩ := fullSeed_unit_charts_le X C f B c hc
  obtain ⟨x,hx⟩ := fullRadialWeightMap_affine_surjective X C f U V hf ha k b m hbk j 1
    (by rw [hj,one_mul])
    (((fullRadialWeightPiece C b m).presheaf.map (homOfLE hVB).op) y)
  exact ⟨V.1,hVB,hcV,x,hx⟩

end
end RationalCurves.JetAlgebra
