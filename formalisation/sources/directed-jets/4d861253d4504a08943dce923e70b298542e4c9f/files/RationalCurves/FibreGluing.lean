import RationalCurves.FibreDivision

/-! A section over a neighbourhood of the fibre gives a global
section of the restriction by gluing its image with zero. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite
universe u
namespace RationalCurves.Fibre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {Y C : Scheme.{u}}

variable (p : Y ⟶ C) (c : C) (M : Y.Modules) (hc : IsClosed ({c} : Set C))

include hc in
theorem extend {U : C.Opens} (h : c ∈ U) (s : Γ(M,p ⁻¹ᵁ U)) :
    ∃ t : Γ(quotient p c M,⊤),
      (quotient p c M).res (le_top : p ⁻¹ᵁ U ≤ ⊤) t = (restrict p c M).app (p ⁻¹ᵁ U) s := by
  let F := quotient p c M
  let q := restrict p c M
  let T := {y : C // y ≠ c}
  choose V hy v hv using fun y : T => Point.off c hc y.property
  let W : Option T → Y.Opens
    | none => p ⁻¹ᵁ U
    | some y => p ⁻¹ᵁ V y
  let a : ∀ i : Option T, Γ(F,W i)
    | none => q.app _ s
    | some _ => 0
  have cover : (⊤ : Y.Opens) ≤ iSup W := by
    intro x _
    apply Opens.mem_iSup.mpr
    by_cases e : p x = c
    · exact ⟨none,show p x ∈ U from e.symm ▸ h⟩
    · exact ⟨some ⟨p x,e⟩,hy _⟩
  have zero (y : T) {A : Y.Opens} (b : A ≤ p ⁻¹ᵁ U) (d : A ≤ p ⁻¹ᵁ V y) :
      F.res b (q.app _ s) = 0 :=
    (Pfaffian.res_apply q b s).symm.trans (off_zero p c M (v y) (hv y) d _)
  have comp : TopCat.Presheaf.IsCompatible F.presheaf W a := by
    rintro (_|x) (_|y)
    · rfl
    · exact (zero y inf_le_left inf_le_right).trans (map_zero _).symm
    · exact (map_zero _).trans (zero x inf_le_right inf_le_left).symm
    · exact (map_zero _).trans (map_zero _).symm
  let Q : TopCat.Sheaf Ab Y := ⟨_,F.isSheaf⟩
  obtain ⟨t,ht,-⟩ := Q.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top) cover a comp
  exact ⟨t,ht none⟩

end
end RationalCurves.Fibre
