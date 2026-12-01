import Negativity.DegreeSemanticZeroSchemeCanonicalOrder
import Negativity.DegreeEulerCurvePrerequisites
import Negativity.DegreeEulerResidueSum
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree

/-! The canonical section of any effective Cartier divisor on a singular
proper integral curve has a finite zero scheme, and its invertible-sheaf
Euler degree is the weighted sum of actual stalk lengths of that scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order Opposite

namespace Negativity

universe u

theorem effectiveCartier_canonicalSection_ne_zero
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    (Stacks.Divisors.canonicalSection E) ≠ 0 := by
  have hv := effectiveCartier_canonicalSection_genericFrame_injective E
  intro hzero
  have h10 : (1 : C.presheaf.stalk (genericPoint C)) = 0 := by
    apply hv
    simp only [hzero, one_smul, zero_smul]
    exact map_zero _
  exact one_ne_zero h10

theorem effectiveCartier_subscheme_isFinite_over_field
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    IsFinite (E.subschemeι ≫ sC) := by
  let L := Stacks.Divisors.modulesInvertibleSheaf E
  have hnon : (Stacks.Divisors.canonicalSections E).eval (op (⊤ : C.Opens)) ≠ 0 := by
    rw [Stacks.Divisors.canonicalSections_eval_top]
    exact effectiveCartier_canonicalSection_ne_zero E
  have hfinite := isFinite_zeroScheme_of_eval_top_ne_zero k sC
    (properIntegralCurve_topologicalKrullDim_le_one sC hC)
    L (Stacks.Divisors.canonicalSections E) hnon
  rw [Stacks.Divisors.canonicalSections_eval_top,
    Stacks.Divisors.zeroScheme_canonicalSection' E] at hfinite
  exact hfinite

theorem effectiveCartier_eulerDegree_eq_weightedZeroSchemeLength
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    let L := Stacks.Divisors.modulesInvertibleSheaf E
    @invertibleCurveDegree k _ C sC _
      (properIntegralCurve_topologicalKrullDim_le_one sC hC) L inferInstance =
      ((∑ᶠ z : E.subscheme,
        (Module.length (E.subscheme.presheaf.stalk z)
          (E.subscheme.presheaf.stalk z)).toNat *
          (E.subschemeι ≫ sC).residueDegree z : ℕ) : ℤ) := by
  let L := Stacks.Divisors.modulesInvertibleSheaf E
  let g := E.subschemeι ≫ sC
  letI : IsFinite g := effectiveCartier_subscheme_isFinite_over_field sC hC E
  letI : Algebra k Γ(E.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  have hEuler :=
    invertibleCurveDegree_eq_finrank_globalSections_zeroScheme_of_dim_le_one
      k sC (properIntegralCurve_topologicalKrullDim_le_one sC hC)
      L (Stacks.Divisors.canonicalSections E)
      (by rw [Stacks.Divisors.canonicalSections_eval_top]
          exact effectiveCartier_canonicalSection_ne_zero E)
      E (by rw [Stacks.Divisors.canonicalSections_eval_top,
        Stacks.Divisors.zeroScheme_canonicalSection' E])
  have hSum := finrank_globalSections_eq_finsum_length_mul_residueDegree g
  exact hEuler.trans (congrArg (fun n : ℕ => (n : ℤ)) hSum)

end Negativity
