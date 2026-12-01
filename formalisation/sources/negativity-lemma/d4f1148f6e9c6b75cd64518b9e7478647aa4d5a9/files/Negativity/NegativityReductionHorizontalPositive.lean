import Negativity.NegativityReductionBaseSection
import Negativity.NegativityReductionOrderAtCenter
import Negativity.ExceptionalCyclePrincipalCoefficients
import Negativity.PushforwardSemanticCodimOneOrdinary

/-! Along a nonexceptional codimension-one strict transform where a
regular base function vanishes, the denominator-cleared adjusted divisor
has a strictly positive coefficient. Effective birational pushforward
controls the original D coefficient; local-ring nonunit preservation gives
positive order of the base function. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem adjusted_divisor_positive_at_horizontal_base_zero
    {Y X : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral X] [IsLocallyNoetherian X]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (hpush : EffectiveCycle (pushforwardCycle f D))
    (n b a : ℕ) (hn : 0 < n) (hb : 0 < b) (ha : 0 < a)
    (U : X.Opens) [Nonempty U]
    (g : Γ(X, U)) (hg : g ≠ 0)
    (z : Y) (hzco : coheight z = 1)
    (hxco : coheight (f.base z) = 1)
    (hzU : f.base z ∈ U)
    (hgzero : ¬ IsUnit (X.presheaf.germ U (f.base z) hzU g)) :
    0 < ((((b • (n • D)) + principalQWeilDivisor Y
      ((birationalMorphism_functionFieldEquiv f hf
        (X.germToFunctionField U g)) ^ a) : QWeilDivisor Y) :
      AlgebraicCycle Y ℚ) z) := by
  let h : Y.functionField := birationalMorphism_functionFieldEquiv f hf
    (X.germToFunctionField U g)
  have hh : h ≠ 0 := birational_baseSection_rational_ne_zero f hf U g hg
  have hDnonneg : 0 ≤ ((D : AlgebraicCycle Y ℚ) z) := by
    have hcoeff := pushforwardCycle_apply_codimOne_birational
      hnormalX f hf D z hxco
    simpa [hcoeff] using hpush (f.base z)
  have horder : 0 < Y.ord h z := by
    apply normalScheme_ord_pos_of_pulled_base_nonunit
      hnormalY f z hzco
      (X.presheaf.germ U (f.base z) hzU g) hgzero h hh
    exact birational_baseSection_rational_stalkMap f hf U g z hzU
  rw [nsmul_addPrincipal_pow_coefficient D n b a h hh z]
  have hbn : (0 : ℚ) < (b * n : ℕ) := by
    exact_mod_cast Nat.mul_pos hb hn
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hordq : (0 : ℚ) < (Y.ord h z : ℚ) := by exact_mod_cast horder
  nlinarith [mul_nonneg hbn.le hDnonneg, mul_pos haq hordq]

end Negativity
