import Negativity.DegreeSemanticZeroSchemeEffectiveEuler
import Negativity.DegreeSemanticZeroSchemeEffectiveWeighted
import Negativity.DegreeSemanticFinsumCast

/-! On a possibly singular proper integral curve, the conventional Euler
degree of `𝒪(E)` equals the residue-weighted degree of the genuine canonical
meromorphic Weil divisor of an arbitrary effective Cartier divisor `E`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem effectiveCartier_eulerDegree_eq_canonicalMeromorphicWeilDegree
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    ((@invertibleCurveDegree k _ C sC _
        (properIntegralCurve_topologicalKrullDim_le_one sC hC)
        (Stacks.Divisors.modulesInvertibleSheaf E) inferInstance : ℤ) : ℚ) =
      curveWeilDegree sC (effectiveCartier_canonicalQWeil E) := by
  let g := E.subschemeι ≫ sC
  letI : IsFinite g := effectiveCartier_subscheme_isFinite_over_field sC hC E
  letI : Finite E.subscheme := finite_of_isFinite_over_field k g
  let w : E.subscheme → ℕ := fun z =>
    (Module.length (E.subscheme.presheaf.stalk z)
      (E.subscheme.presheaf.stalk z)).toNat * g.residueDegree z
  have hEuler := effectiveCartier_eulerDegree_eq_weightedZeroSchemeLength sC hC E
  have hWeil := effectiveCartier_curveWeilDegree_eq_weightedZeroSchemeLength sC hC E
  have hCast : ((∑ᶠ z, w z : ℕ) : ℚ) = ∑ᶠ z, (w z : ℚ) :=
    natCast_finsum_of_finiteSupport w (Set.toFinite _)
  calc
    ((@invertibleCurveDegree k _ C sC _
        (properIntegralCurve_topologicalKrullDim_le_one sC hC)
        (Stacks.Divisors.modulesInvertibleSheaf E) inferInstance : ℤ) : ℚ) =
        ((∑ᶠ z, w z : ℕ) : ℚ) := by
      rw [hEuler]
      norm_cast
    _ = ∑ᶠ z, (w z : ℚ) := hCast
    _ = curveWeilDegree sC (effectiveCartier_canonicalQWeil E) := hWeil.symm

end Negativity
