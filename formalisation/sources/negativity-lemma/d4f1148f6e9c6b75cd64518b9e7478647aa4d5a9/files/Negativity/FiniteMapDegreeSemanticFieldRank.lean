import Negativity.FiniteMapDegreeSemanticActualBaseFiber
import Negativity.FiniteMapDegreeSemanticGenericRank
import Mathlib.AlgebraicGeometry.FunctionField

/-! The generic field map of a dominant finite curve morphism, and
its compatibility with affine chart maps. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private theorem germ_stalkCongr_of_eq
    (B : Scheme.{u}) (U : B.Opens) {x y : B} (h : x = y)
    (hx : x ∈ U) (hy : y ∈ U) (r : Γ(B, U)) :
    (B.presheaf.stalkCongr (.of_eq h)).hom.hom
      ((B.presheaf.germ U x hx).hom r) =
        (B.presheaf.germ U y hy).hom r := by
  cases h
  simpa [TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_refl]

def dominantFunctionFieldHom
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B) :
    B.functionField →+* C.functionField :=
  (((B.presheaf.stalkCongr (.of_eq hmap.symm)).hom ≫
    f.stalkMap (genericPoint C)).hom)

theorem dominantFunctionFieldHom_injective
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B) :
    Function.Injective (dominantFunctionFieldHom f hmap) :=
  (dominantFunctionFieldHom f hmap).injective

theorem dominantFunctionFieldHom_affine_apply
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)]
    (r : Γ(B, U)) :
    dominantFunctionFieldHom f hmap ((B.germToFunctionField U).hom r) =
      (C.germToFunctionField (f ⁻¹ᵁ U)).hom ((f.app U).hom r) := by
  have hx : f (genericPoint C) ∈ U := by
    rw [hmap]
    exact ((genericPoint_spec B).mem_open_set_iff U.isOpen).mpr
      (by simpa using (show U.carrier.Nonempty from
        let ⟨z⟩ := ‹Nonempty U›; ⟨z.1, z.2⟩))
  calc
    dominantFunctionFieldHom f hmap ((B.germToFunctionField U).hom r) =
        (f.stalkMap (genericPoint C)).hom
          ((B.presheaf.germ U (f (genericPoint C)) hx).hom r) := by
      change (f.stalkMap (genericPoint C)).hom
        ((B.presheaf.stalkCongr (.of_eq hmap.symm)).hom.hom
          ((B.germToFunctionField U).hom r)) = _
      congr 1
      exact germ_stalkCongr_of_eq B U hmap.symm _ hx r
    _ = (C.germToFunctionField (f ⁻¹ᵁ U)).hom ((f.app U).hom r) :=
      f.germ_stalkMap_apply U (genericPoint C) hx r

end Negativity
