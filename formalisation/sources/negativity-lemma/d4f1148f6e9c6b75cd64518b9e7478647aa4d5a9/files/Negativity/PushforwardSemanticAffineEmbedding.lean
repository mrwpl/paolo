import Negativity.PushforwardSemanticGenericGerm

/-! On each nonempty target open, the regular sections of its birational
preimage embed in the target function field compatibly with the actual
section-pullback ring map. This is the algebra input for the finite
birational normal-domain affine-isomorphism theorem. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem birationalMorphism_exists_injective_algHom_sections
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (V : X.Opens) [Nonempty V] :
    let U := f ⁻¹ᵁ V
    letI : Nonempty U :=
      ⟨⟨genericPoint Y, by
        change f.base (genericPoint Y) ∈ V
        rw [birationalMorphism_maps_genericPoint f hf]
        exact ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
          (by simpa using (inferInstance : Nonempty V))⟩⟩
    letI : Algebra Γ(X, V) Γ(Y, U) := (f.app V).hom.toAlgebra
    ∃ j : Γ(Y, U) →ₐ[Γ(X, V)] X.functionField,
      Function.Injective j := by
  let U : Y.Opens := f ⁻¹ᵁ V
  letI : Nonempty U :=
    ⟨⟨genericPoint Y, by
      change f.base (genericPoint Y) ∈ V
      rw [birationalMorphism_maps_genericPoint f hf]
      exact ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
        (by simpa using (inferInstance : Nonempty V))⟩⟩
  letI : Algebra Γ(X, V) Γ(Y, U) := (f.app V).hom.toAlgebra
  let e := birationalMorphism_functionFieldEquiv f hf
  let j : Γ(Y, U) →ₐ[Γ(X, V)] X.functionField := {
    toRingHom := e.symm.toRingHom.comp (Y.germToFunctionField U).hom
    commutes' := by
      intro r
      have h := birationalMorphism_functionFieldEquiv_germ f hf V r
      change e ((X.germToFunctionField V).hom r) =
        (Y.germToFunctionField U).hom ((f.app V).hom r) at h
      change e.symm ((Y.germToFunctionField U).hom ((f.app V).hom r)) =
        (X.germToFunctionField V).hom r
      rw [← h]
      exact e.symm_apply_apply _ }
  refine ⟨j, ?_⟩
  intro a b hab
  apply Y.germToFunctionField_injective U
  apply e.symm.injective
  exact hab

end Negativity
