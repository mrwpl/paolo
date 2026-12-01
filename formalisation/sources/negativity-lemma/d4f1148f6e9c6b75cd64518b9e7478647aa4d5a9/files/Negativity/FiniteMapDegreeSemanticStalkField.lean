import Negativity.FiniteMapDegreeSemanticFieldRank

/-! Compatibility of the actual generic field map with every local
scheme stalk map, not only affine chart sections. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominantFunctionFieldHom_stalk_apply
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (x : C) (z : B.presheaf.stalk (f x)) :
    dominantFunctionFieldHom f hmap
        (algebraMap (B.presheaf.stalk (f x)) B.functionField z) =
      algebraMap (C.presheaf.stalk x) C.functionField
        ((f.stalkMap x).hom z) := by
  obtain ⟨U, hx, r, hr⟩ := B.presheaf.exists_germ_eq z
  letI : Nonempty U := ⟨⟨f x, hx⟩⟩
  have hgen : genericPoint B ∈ U :=
    ((genericPoint_spec B).mem_open_set_iff U.isOpen).mpr
      (by simpa using (show U.carrier.Nonempty from ⟨f x, hx⟩))
  letI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint C, by
    change f.base (genericPoint C) ∈ U
    rw [hmap]
    exact hgen⟩⟩
  rw [← hr]
  rw [B.algebraMap_germ_eq_germToFunctionField hx]
  rw [f.germ_stalkMap_apply U x hx r]
  rw [C.algebraMap_germ_eq_germToFunctionField hx]
  exact dominantFunctionFieldHom_affine_apply f hmap U r

end Negativity
