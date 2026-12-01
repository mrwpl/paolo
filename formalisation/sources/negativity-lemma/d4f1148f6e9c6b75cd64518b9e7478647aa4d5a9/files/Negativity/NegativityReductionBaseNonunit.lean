import Negativity.NegativityReductionSupportCriterion
import Negativity.NegativityReductionBaseSection
import Negativity.ExceptionalCyclePrincipalCoefficients

/-! A negative prime coefficient canceled to zero by a denominator-cleared
base principal adjustment forces the base section to vanish at its center.
This supplies the missing nonunit germ needed for the horizontal-support
incidence theorem; it follows from actual stalk pullback and order. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem baseSection_germ_nonunit_of_negative_principal_boundary
    {Y X : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (n : ℕ) (hn : 0 < n)
    (U : X.Opens) [Nonempty U]
    (g : Γ(X, U)) (hg : g ≠ 0)
    (a b : ℕ) (hb : 0 < b)
    (y : Y) (hyU : f.base y ∈ U)
    (hyneg : ((D : AlgebraicCycle Y ℚ) y) < 0)
    (hyzero :
      (((((b • (n • D)) + principalQWeilDivisor Y
        ((birationalMorphism_functionFieldEquiv f hf
          (X.germToFunctionField U g)) ^ a) : QWeilDivisor Y) :
          AlgebraicCycle Y ℚ) y)) = 0) :
    ¬ IsUnit (X.presheaf.germ U (f.base y) hyU g) := by
  intro hunitX
  let h : Y.functionField := birationalMorphism_functionFieldEquiv f hf
    (X.germToFunctionField U g)
  have hh : h ≠ 0 := birational_baseSection_rational_ne_zero f hf U g hg
  have hyco : coheight y = 1 :=
    negative_coefficient_coheight_one D y hyneg
  let aX := X.presheaf.germ U (f.base y) hyU g
  have hunitY : IsUnit (f.stalkMap y aX) :=
    hunitX.map (f.stalkMap y).hom
  have heq : h = algebraMap (Y.presheaf.stalk y) Y.functionField
      (f.stalkMap y aX) :=
    birational_baseSection_rational_stalkMap f hf U g y hyU
  have hordzero : Y.ord h y = 0 := by
    letI : Ring.KrullDimLE 1 (Y.presheaf.stalk y) :=
      krullDimLE_of_coheight_le hyco.le
    apply (Y.ord_eq_iff hyco hh).2
    change Ring.ordFrac (Y.presheaf.stalk y) h = 1
    rw [heq]
    exact Ring.ordFrac_of_isUnit hunitY
  have hcoeff := nsmul_addPrincipal_pow_coefficient D n b a h hh y
  have hboundary :
      ((b * n : ℕ) : ℚ) * ((D : AlgebraicCycle Y ℚ) y) = 0 := by
    rw [hcoeff, hordzero] at hyzero
    simpa using hyzero
  have hbn : (0 : ℚ) < ((b * n : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos hb hn
  exact (mul_ne_zero (ne_of_gt hbn) (ne_of_lt hyneg)) hboundary

end Negativity
