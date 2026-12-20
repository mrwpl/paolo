import FanoThreefolds.NativeGenusBoundCubicProducts

/-! Affine readings of sections of the complete system and its point filtration.
All spaces lie in one domain, so the division conclusions and the resulting
identities use its ordinary multiplication. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition

open GenusBound.Products
abbrev PlaneRing (k : Type u) [Field k] := MvPolynomial (Fin 3) k

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

/-- The two division laws on an integral primitive hyperplane divisor. -/
structure Primitive (V : Submodule k R) : Prop where
  line : ∀ {s t a b : R}, s ∈ V → t ∈ V → s ≠ 0 → t ∉ Submodule.span k {s} →
    a ∈ V → b ∈ V → s*a = t*b → b ∈ Submodule.span k {s}
  quad : ∀ {s t a b : R}, s ∈ V → t ∈ V → s ≠ 0 → t ∉ Submodule.span k {s} →
    a ∈ V*V → b ∈ V*V → s*a = t*b → ∃ l ∈ V, b = s*l

section
variable {H B : Type*} [AddCommGroup H] [Module k H] [AddCommGroup B] [Module k B]

theorem subspace_product (a : H →ₗ[k] R) (b : B →ₗ[k] R)
    (prod : ∀ x y, ∃ z, b z = a x * a y) :
    LinearMap.range a * LinearMap.range a ≤ LinearMap.range b := by
  refine Submodule.mul_le.mpr ?_
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact prod x y

end

end FanoThreefolds.PanelE.GenusSevenRecognition
