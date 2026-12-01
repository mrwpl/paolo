import Negativity.NegativityReductionNegativeCenters
import Negativity.NegativityReductionBaseSection
import Negativity.ExceptionalCyclePrincipalBoundary

/-! On an affine target chart meeting the negative locus, a single actual
nonzero regular base section clears all negative Cartier coefficients after
a positive integral multiple. The adjusted divisor is effective on the
chart preimage and has a zero coefficient at a negative boundary prime.
This is algebraic preparation for the geometric crossing-curve witness. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem exists_affine_baseSection_denominator_cleared_boundary
    {Y X : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral X]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y) (n : ℕ) (hn : 0 < n)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (hneg : ∃ z : Y, f.base z ∈ U ∧
      ((D : AlgebraicCycle Y ℚ) z) < 0) :
    ∃ g : Γ(X, U), g ≠ 0 ∧
      let h := birationalMorphism_functionFieldEquiv f hf
        (X.germToFunctionField U g)
      ∃ a b : ℕ, 0 < b ∧
        ∃ y : Y, y ∈ f ⁻¹ᵁ U ∧
          ((D : AlgebraicCycle Y ℚ) y) < 0 ∧
          (∀ z : Y, z ∈ f ⁻¹ᵁ U →
            0 ≤ ((((b • (n • D)) + principalQWeilDivisor Y (h ^ a) :
              QWeilDivisor Y) : AlgebraicCycle Y ℚ) z)) ∧
          (((((b • (n • D)) + principalQWeilDivisor Y (h ^ a) :
              QWeilDivisor Y) : AlgebraicCycle Y ℚ) y)) = 0 := by
  obtain ⟨g, hg0, hgvanish⟩ :=
    exists_affineSection_nonzero_vanishing_on_negative_centers
      f hf D U hU
  let h : Y.functionField := birationalMorphism_functionFieldEquiv f hf
    (X.germToFunctionField U g)
  have hh : h ≠ 0 := birational_baseSection_rational_ne_zero f hf U g hg0
  have hregular : ∀ z : Y, z ∈ f ⁻¹ᵁ U →
      h ∈ stalkRegularSubring Y z := by
    intro z hz
    exact birational_baseSection_rational_regular f hf U g z hz
  have hvanishes : ∀ z : Y, z ∈ f ⁻¹ᵁ U →
      ((D : AlgebraicCycle Y ℚ) z) < 0 →
        ∃ a : X.presheaf.stalk (f.base z),
          ¬ IsUnit a ∧
          h = algebraMap (Y.presheaf.stalk z) Y.functionField
            (f.stalkMap z a) := by
    intro z hz hzneg
    refine ⟨X.presheaf.germ U (f.base z) hz g,
      hgvanish z hz hzneg, ?_⟩
    exact birational_baseSection_rational_stalkMap f hf U g z hz
  have hnegV : ∃ z : Y, z ∈ f ⁻¹ᵁ U ∧
      ((D : AlgebraicCycle Y ℚ) z) < 0 := hneg
  obtain ⟨a, b, hb, y, hyV, hyneg, heff, hyzero⟩ :=
    exists_denominator_cleared_principal_boundary
      hnormalY f D n hn h hh (f ⁻¹ᵁ U)
      hregular hvanishes hnegV
  exact ⟨g, hg0, a, b, hb, y, hyV, hyneg, heff, hyzero⟩

end Negativity
