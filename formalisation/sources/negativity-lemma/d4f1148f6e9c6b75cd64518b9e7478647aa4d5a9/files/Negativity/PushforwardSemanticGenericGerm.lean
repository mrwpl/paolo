import Negativity.PushforwardSemanticGenericField

/-! Compatibility of the canonical birational function-field equivalence
with actual regular sections and their generic germs. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem birationalMorphism_functionFieldEquiv_germ
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (V : X.Opens) [Nonempty V] (a : Γ(X, V)) :
    letI : Nonempty (f ⁻¹ᵁ V) :=
      ⟨⟨genericPoint Y, by
        change f.base (genericPoint Y) ∈ V
        rw [birationalMorphism_maps_genericPoint f hf]
        exact ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
          (by simpa using (inferInstance : Nonempty V))⟩⟩
    birationalMorphism_functionFieldEquiv f hf (X.germToFunctionField V a) =
      Y.germToFunctionField (f ⁻¹ᵁ V) (f.app V a) := by
  letI : Nonempty (f ⁻¹ᵁ V) :=
    ⟨⟨genericPoint Y, by
      change f.base (genericPoint Y) ∈ V
      rw [birationalMorphism_maps_genericPoint f hf]
      exact ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
        (by simpa using (inferInstance : Nonempty V))⟩⟩
  let η := genericPoint Y
  have hgen : f.base η = genericPoint X :=
    birationalMorphism_maps_genericPoint f hf
  have hx : f.base η ∈ V := by
    rw [hgen]
    exact ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
      (by simpa using (inferInstance : Nonempty V))
  have hηV : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
      (by simpa using (inferInstance : Nonempty V))
  have hgerm :
      (X.presheaf.stalkCongr (.of_eq hgen.symm)).hom
          (X.germToFunctionField V a) =
        X.presheaf.germ V (f.base η) hx a := by
    have hcomp := X.presheaf.germ_stalkSpecializes hηV
      (Inseparable.of_eq hgen.symm).ge
    have happ := congrArg
      (fun q : Γ(X, V) ⟶ X.presheaf.stalk (f.base η) => q a) hcomp
    simpa only [TopCat.Presheaf.stalkCongr_hom,
      ConcreteCategory.comp_apply] using happ
  change (f.stalkMap η) ((X.presheaf.stalkCongr (.of_eq hgen.symm)).hom
      (X.germToFunctionField V a)) =
    Y.germToFunctionField (f ⁻¹ᵁ V) (f.app V a)
  rw [hgerm]
  exact f.germ_stalkMap_apply V η hx a

end Negativity
