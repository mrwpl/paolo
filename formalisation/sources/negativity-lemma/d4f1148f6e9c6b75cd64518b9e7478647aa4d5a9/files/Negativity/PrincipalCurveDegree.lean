import Negativity.PrincipalSupport
import Negativity.CurveWeilDegree

/-! Weighted degree of the genuine principal Weil divisor on a proper curve.
The theorem that this degree vanishes for every nonzero rational function is
the remaining product-formula dependency. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

def principalCurveDegree {K : CommRingCat.{u}} [Field K]
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    (sC : C ⟶ Spec K) [IsProper sC]
    (f : C.functionField) : ℚ :=
  curveWeilDegree sC (principalQWeilDivisor C f)

@[simp]
theorem principalCurveDegree_zero {K : CommRingCat.{u}} [Field K]
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    (sC : C ⟶ Spec K) [IsProper sC] :
    principalCurveDegree sC 0 = 0 := by
  simp [principalCurveDegree, curveWeilDegree_zero]

theorem principalCurveDegree_mul {K : CommRingCat.{u}} [Field K]
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    (sC : C ⟶ Spec K) [IsProper sC]
    (f g : C.functionField) (hf : f ≠ 0) (hg : g ≠ 0) :
    principalCurveDegree sC (f * g) =
      principalCurveDegree sC f + principalCurveDegree sC g := by
  simp [principalCurveDegree, principalQWeilDivisor_mul C f g hf hg,
    curveWeilDegree_add]

theorem principalCurveDegree_inv {K : CommRingCat.{u}} [Field K]
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    (sC : C ⟶ Spec K) [IsProper sC]
    (f : C.functionField) (hf : f ≠ 0) :
    principalCurveDegree sC f⁻¹ = -principalCurveDegree sC f := by
  simp [principalCurveDegree, principalQWeilDivisor_inv C f hf,
    curveWeilDegree_neg]

theorem principalCurveDegree_globalUnit {K : CommRingCat.{u}} [Field K]
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    [Nonempty (⊤ : C.Opens)]
    (sC : C ⟶ Spec K) [IsProper sC]
    (a : Γ(C, ⊤)) (ha : IsUnit a) :
    principalCurveDegree sC (C.germToFunctionField ⊤ a) = 0 := by
  simp [principalCurveDegree, principalQWeilDivisor_of_globalUnit C a ha,
    curveWeilDegree_zero]

/-- Every nonzero global regular function on a proper integral curve is a
unit; its principal divisor and weighted degree therefore vanish. -/
theorem principalCurveDegree_globalRegular {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    [Nonempty (⊤ : C.Opens)]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (a : Γ(C, ⊤)) (ha : a ≠ 0) :
    principalCurveDegree sC (C.germToFunctionField ⊤ a) = 0 := by
  letI : Field Γ(C, ⊤) :=
    (isField_of_universallyClosed (K := k) sC).toField
  exact principalCurveDegree_globalUnit sC a (isUnit_iff_ne_zero.mpr ha)

/-- The constant case of the principal-degree problem: every nonzero element
of the base field gives a zero principal divisor on any proper integral
curve, without a normality or characteristic assumption. -/
theorem principalCurveDegree_baseConstant {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    [Nonempty (⊤ : C.Opens)]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (c : k) (hc : c ≠ 0) :
    principalCurveDegree sC
      (C.germToFunctionField ⊤
        (((Scheme.ΓSpecIso (.of k)).inv ≫ sC.appTop).hom c)) = 0 := by
  have hunit : IsUnit c := isUnit_iff_ne_zero.mpr hc
  exact principalCurveDegree_globalUnit sC _
    (hunit.map (((Scheme.ΓSpecIso (.of k)).inv ≫ sC.appTop).hom))

end Negativity
