import Negativity.DegreeSemanticZeroSchemeEffectiveCoefficient
import Negativity.DegreeSemanticZeroSchemeEffectiveGenericAvoidance
import Negativity.DegreeSemanticZeroSchemeQuotient
import Negativity.DegreeSemanticZeroSchemeSupport
import Negativity.DegreeSemanticResidueDegreeOne
import Negativity.FiniteMapDegreeSemanticResidueComp
import Negativity.DegreeSemanticFinsumImage
import Negativity.CurveFiberCoheight
import Negativity.CurveWeilDegree

/-! The weighted degree of the canonical meromorphic Weil divisor of an
arbitrary effective Cartier divisor equals the weighted local lengths of its
actual finite zero scheme on a proper integral curve, including singular
points. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem effectiveCartier_canonicalQWeil_support_subset_subscheme
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    Function.support (effectiveCartier_canonicalQWeil E : AlgebraicCycle C ℚ) ⊆
      Set.range E.subschemeι := by
  intro x hx
  by_contra hnot
  have hx1 : coheight x = 1 := (effectiveCartier_canonicalQWeil E).2 hx
  have hcoeff := effectiveCartier_canonicalQWeil_coefficient_eq_localLength E x hx1
  have hzero := idealSheaf_quotientLength_zero_of_notMem_range E x hnot
  rw [hzero] at hcoeff
  exact hx (by simpa using hcoeff)

theorem effectiveCartier_subscheme_point_coheight_one
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (hC : Order.krullDim C = 1)
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E]
    (z : E.subscheme) : coheight (E.subschemeι z) = 1 := by
  have hzmem : E.subschemeι z ∈ (E.support : Set C) := by
    rw [← E.range_subschemeι]
    exact ⟨z, rfl⟩
  have hneq : E.subschemeι z ≠ genericPoint C := by
    intro heq
    apply effectiveCartier_genericPoint_notMem_support E
    rw [← heq]
    exact hzmem
  exact coheight_eq_one_of_ne_genericPoint C hC (E.subschemeι z) hneq

theorem effectiveCartier_canonicalQWeil_weight_at_point
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (sC : C ⟶ Spec (.of k))
    (hC : Order.krullDim C = 1)
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E]
    (z : E.subscheme) :
    (((Module.length (E.subscheme.presheaf.stalk z)
      (E.subscheme.presheaf.stalk z)).toNat *
      (E.subschemeι ≫ sC).residueDegree z : ℕ) : ℚ) =
      sC.residueDegree (E.subschemeι z) •
        (effectiveCartier_canonicalQWeil E : AlgebraicCycle C ℚ)
          (E.subschemeι z) := by
  have hx := effectiveCartier_subscheme_point_coheight_one hC E z
  have hcoeff := effectiveCartier_canonicalQWeil_coefficient_eq_localLength
    E (E.subschemeι z) hx
  rw [← idealSheaf_subschemeStalkLength_eq_ambientQuotientLength E z] at hcoeff
  have hres : sC.residueDegree (E.subschemeι z) =
      (E.subschemeι ≫ sC).residueDegree z := by
    simpa [subschemeι_residueDegree_one E z] using
      (scheme_residueDegree_comp E.subschemeι sC z)
  rw [hcoeff, hres]
  simp only [Nat.cast_mul, nsmul_eq_mul]
  ring

theorem effectiveCartier_curveWeilDegree_eq_weightedZeroSchemeLength
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    curveWeilDegree sC (effectiveCartier_canonicalQWeil E) =
      ∑ᶠ z : E.subscheme,
        (((Module.length (E.subscheme.presheaf.stalk z)
          (E.subscheme.presheaf.stalk z)).toNat *
          (E.subschemeι ≫ sC).residueDegree z : ℕ) : ℚ) := by
  let D := effectiveCartier_canonicalQWeil E
  let w : C → ℚ := fun x => sC.residueDegree x • (D : AlgebraicCycle C ℚ) x
  have hw : Function.support w ⊆ Set.range E.subschemeι := by
    intro x hx
    apply effectiveCartier_canonicalQWeil_support_subset_subscheme E
    intro hDx
    apply hx
    change sC.residueDegree x • (D : AlgebraicCycle C ℚ) x = 0
    rw [hDx]
    simp
  have hi : Function.Injective E.subschemeι := E.subschemeι.isClosedEmbedding.injective
  change (∑ᶠ x, w x) = _
  rw [finsum_eq_finsum_comp_of_support_subset_range E.subschemeι hi w hw]
  apply finsum_congr
  intro z
  exact (effectiveCartier_canonicalQWeil_weight_at_point sC hC E z).symm

end Negativity
