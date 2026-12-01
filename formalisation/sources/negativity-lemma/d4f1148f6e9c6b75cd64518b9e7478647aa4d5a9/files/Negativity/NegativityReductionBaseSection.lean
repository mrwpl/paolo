import Negativity.PushforwardSemanticGenericGerm
import Negativity.NegativityReductionRegularOrder

/-! A regular section on a nonempty target open becomes a genuine rational
function on the source through the audited birational function-field map.
It is regular on the whole preimage and its value at each source stalk is
the image of the actual target germ. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem birational_baseSection_rational_ne_zero
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (U : X.Opens) [Nonempty U] (g : Γ(X, U)) (hg : g ≠ 0) :
    birationalMorphism_functionFieldEquiv f hf
      (X.germToFunctionField U g) ≠ 0 := by
  have hbase : X.germToFunctionField U g ≠ 0 := by
    intro hz
    apply hg
    apply X.germToFunctionField_injective U
    simpa using hz
  intro hz
  apply hbase
  apply (birationalMorphism_functionFieldEquiv f hf).injective
  simpa using hz

theorem birational_baseSection_rational_stalkMap
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (U : X.Opens) [Nonempty U] (g : Γ(X, U))
    (z : Y) (hz : f.base z ∈ U) :
    birationalMorphism_functionFieldEquiv f hf
      (X.germToFunctionField U g) =
        algebraMap (Y.presheaf.stalk z) Y.functionField
          (f.stalkMap z (X.presheaf.germ U (f.base z) hz g)) := by
  letI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨z, hz⟩⟩
  rw [birationalMorphism_functionFieldEquiv_germ f hf U g]
  rw [f.germ_stalkMap_apply U z hz g]
  exact (Y.algebraMap_germ_eq_germToFunctionField hz (f.app U g)).symm

theorem birational_baseSection_rational_regular
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (U : X.Opens) [Nonempty U] (g : Γ(X, U))
    (z : Y) (hz : f.base z ∈ U) :
    birationalMorphism_functionFieldEquiv f hf
      (X.germToFunctionField U g) ∈ stalkRegularSubring Y z := by
  refine ⟨f.stalkMap z (X.presheaf.germ U (f.base z) hz g), ?_⟩
  exact (birational_baseSection_rational_stalkMap f hf U g z hz).symm

end Negativity
