import RationalCurves.EveryPoint.LineCoordinate
import Mathlib.AlgebraicGeometry.FunctionField
import MiyaokaMori.AlgebraicGeometry.Proj.Twist.RelativeProjEvaluationScalar

/-! Subtract the value on the zero section so that the resulting
coordinate specialises to zero. Pass through the stalk isomorphism
of the affine chart of the ruled surface. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

theorem translated_variable {B T W : Scheme.{u}} [IsIntegral B] [IsIntegral W]
    (s : B ⟶ T) (j : T ⟶ W) [IsOpenImmersion j] (π : T ⟶ B)
    (hs : s ≫ π = 𝟙 B) {U : B.Opens} (hU : genericPoint B ∈ U)
    (e : Γ(T,π ⁻¹ᵁ U) ≃+* Polynomial Γ(B,U))
    (he : ∀ a : Γ(B,U), e (π.app U a) = Polynomial.C a) :
    ∃ t : W.presheaf.stalk ((s ≫ j) (genericPoint B)), t ≠ 0 ∧
      (s ≫ j).stalkMap (genericPoint B) t = 0 := by
  letI : Nonempty U := ⟨⟨_,hU⟩⟩
  letI : Nonempty T := ⟨s (genericPoint B)⟩
  have : IsIntegral T := isIntegral_of_isOpenImmersion j
  have hi : U ≤ s ⁻¹ᵁ (π ⁻¹ᵁ U) := by rw [← Scheme.Hom.comp_preimage,hs]; exact le_rfl
  let r := (s.appLE _ _ hi).hom
  have hr (a : Γ(B,U)) : r (π.app U a) = a := by
    have h : π.app U ≫ s.appLE (π ⁻¹ᵁ U) U hi = 𝟙 Γ(B,U) := by
      rw [← Scheme.Hom.comp_appLE]
      rw [Scheme.Hom.appLE_of_eq hs]
      exact (Scheme.Hom.appLE_eq_app (U := U) (𝟙 B))
    exact ConcreteCategory.congr_hom h a
  let X := e.symm Polynomial.X
  let b := X - π.app U (r X)
  have hb : b ≠ 0 := by
    intro h
    have hx := congrArg e (sub_eq_zero.mp (show X - π.app U (r X) = 0 from h))
    rw [he] at hx
    exact Polynomial.X_ne_C (r X) ((e.apply_symm_apply _).symm.trans hx)
  have hz : r b = 0 := by simp only [b,map_sub,hr,sub_self]
  let g := T.presheaf.germ (π ⁻¹ᵁ U) _ (show s (genericPoint B) ∈ π ⁻¹ᵁ U from hi hU)
  obtain ⟨t,ht⟩ := (ConcreteCategory.bijective_of_isIso (j.stalkMap (s (genericPoint B)))).2 (g b)
  refine ⟨t,fun h => hb ?_,?_⟩
  · apply germ_injective_of_isIntegral T (s (genericPoint B)) (hi hU)
    change g b = g 0
    rw [← ht,h]
    simp
  · rw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply]
    refine (congrArg (s.stalkMap (genericPoint B)) ht).trans ?_
    have h := congrArg (B.presheaf.germ U _ hU) hz
    change B.presheaf.germ U _ hU ((s.appLE _ _ hi) b) = _ at h
    rw [Scheme.Hom.appLE,CommRingCat.comp_apply,B.presheaf.germ_res_apply] at h
    dsimp only [g]
    rw [s.germ_stalkMap_apply]
    exact h.trans (map_zero (B.presheaf.germ U _ hU).hom)

variable {K : Type u} [Field K] (B : SmoothProjectiveCurve K)

theorem marked_variable :
    ∃ t : (cylinder B).toScheme.presheaf.stalk (zeroMark B (genericPoint B.carrier)),
      t ≠ 0 ∧ (zeroMark B).stalkMap (genericPoint B.carrier) t = 0 := by
  have h : lineZero B ≫ lineIn B = zeroMark B :=
    ruledSurface.zeroSection_comp_totalSpaceIncl (trivialLine B)
  have : IsOpenImmersion (lineIn B) := ruledSurface.totalSpaceIncl_isOpenImmersion _
  obtain ⟨_,⟨U,hU,rfl⟩,hu,_⟩ := B.carrier.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint B.carrier)) isOpen_univ
  obtain ⟨e,he⟩ := line_coordinate B ⟨U,hU⟩
  rw [← h]
  exact translated_variable (lineZero B) (lineIn B) (lineSpace B).hom
    (Scheme.zeroSection_comp _) hu e he

end
end RationalCurves.EveryPoint
