import Negativity.ExceptionalCyclePrincipalClear
import Negativity.NegativityReductionRegularOrder

/-! A genuine local principal rational function, once supplied, yields an
honest Cartier multiple whose principal adjustment is effective on the
chosen open and has zero coefficient at a negative exceptional boundary.
The existence of the function and the crossing curve are separate geometry. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem exists_denominator_cleared_principal_boundary
    {Y X : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) (D : QWeilDivisor Y)
    (n : ℕ) (hn : 0 < n)
    (h : Y.functionField) (hh : h ≠ 0)
    (V : Y.Opens)
    (hregular : ∀ z : Y, z ∈ V → h ∈ stalkRegularSubring Y z)
    (hvanishes : ∀ z : Y, z ∈ V →
      ((D : AlgebraicCycle Y ℚ) z) < 0 →
        ∃ a : X.presheaf.stalk (f.base z),
          ¬ IsUnit a ∧
          h = algebraMap (Y.presheaf.stalk z) Y.functionField
            (f.stalkMap z a))
    (hneg : ∃ z : Y, z ∈ V ∧
      ((D : AlgebraicCycle Y ℚ) z) < 0) :
    ∃ a b : ℕ, 0 < b ∧
      ∃ y : Y, y ∈ V ∧ ((D : AlgebraicCycle Y ℚ) y) < 0 ∧
        (∀ z : Y, z ∈ V →
          0 ≤ ((((b • (n • D)) + principalQWeilDivisor Y (h ^ a) :
            QWeilDivisor Y) : AlgebraicCycle Y ℚ) z)) ∧
        (((((b • (n • D)) + principalQWeilDivisor Y (h ^ a) :
            QWeilDivisor Y) : AlgebraicCycle Y ℚ) y)) = 0 := by
  obtain ⟨y, hyV, hyneg, hqpos, hyzero, hqbound⟩ :=
    exists_principal_order_ratio_boundary hnormalY f D h hh V
      hregular hvanishes hneg
  let q : ℚ := (-((D : AlgebraicCycle Y ℚ) y)) / (Y.ord h y : ℚ)
  obtain ⟨a, b, hb, hqrepr⟩ :=
    exists_nat_ratio_at_cartier_index q hqpos n hn
  have hbn : 0 < b * n := Nat.mul_pos hb hn
  have heffV : ∀ z : Y, z ∈ V →
      0 ≤ ((((b • (n • D)) + principalQWeilDivisor Y (h ^ a) :
        QWeilDivisor Y) : AlgebraicCycle Y ℚ) z) := by
    apply nsmul_addPrincipal_pow_effective_on_open_of_ratio D n b a hbn h hh V
    intro z hz
    rw [← hqrepr]
    exact hqbound z hz
  refine ⟨a, b, hb, y, hyV, hyneg, heffV, ?_⟩
  rw [nsmul_addPrincipal_pow_coefficient D n b a h hh y]
  have hden : 0 < ((b * n : ℕ) : ℚ) := by exact_mod_cast hbn
  have heq : ((b * n : ℕ) : ℚ) * ((D : AlgebraicCycle Y ℚ) y) +
      (a : ℚ) * (Y.ord h y : ℚ) =
      ((b * n : ℕ) : ℚ) *
        (((D : AlgebraicCycle Y ℚ) y) + q * (Y.ord h y : ℚ)) := by
    rw [hqrepr]
    field_simp
  rw [heq, hyzero, mul_zero]

end Negativity
