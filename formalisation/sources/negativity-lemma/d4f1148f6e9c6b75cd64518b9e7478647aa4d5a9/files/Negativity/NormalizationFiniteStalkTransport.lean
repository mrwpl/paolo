import Negativity.NormalizationFiniteGenericMap

/-! A dependent-transport form of naturality of germs under a scheme
morphism, used when a dominant morphism maps generic point to generic point. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Naturality of germs after explicitly identifying the target point of a
morphism. The target point is a variable so the equality can be eliminated
without adding any mathematical hypothesis. -/
theorem germ_stalkMap_cast
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (y : Y) (h : f x = y)
    (U : Y.Opens) (hy : y ∈ U) (a : Γ(Y, U)) :
    let hx : f x ∈ U := h.symm ▸ hy
    let ψ : Y.presheaf.stalk y →+* X.presheaf.stalk x :=
      h ▸ (f.stalkMap x).hom
    ψ ((Y.presheaf.germ U y hy).hom a) =
      (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom ((f.app U).hom a) := by
  cases h
  exact f.germ_stalkMap_apply U x hy a

/-- The same naturality equation for a stalk homomorphism transported by
rewriting its source stalk, matching the construction of the normalization
map on generic stalks. -/
theorem germ_stalkMap_rewrite
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (y : Y) (h : f x = y)
    (U : Y.Opens) (hy : y ∈ U) (a : Γ(Y, U)) :
    let hx : f x ∈ U := h.symm ▸ hy
    let ψ : Y.presheaf.stalk y →+* X.presheaf.stalk x := by
      let g : Y.presheaf.stalk (f x) →+* X.presheaf.stalk x := (f.stalkMap x).hom
      rw [h] at g
      exact g
    ψ ((Y.presheaf.germ U y hy).hom a) =
      (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom ((f.app U).hom a) := by
  cases h
  exact f.germ_stalkMap_apply U x hy a

end Negativity
