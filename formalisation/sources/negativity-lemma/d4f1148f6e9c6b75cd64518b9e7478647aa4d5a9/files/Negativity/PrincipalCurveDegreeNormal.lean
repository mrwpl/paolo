import Negativity.WeightedOrderSplit

/-! Degree zero for the principal Weil divisor of a nonzero rational function
on a proper normal integral curve, via its finite map to the projective line. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private local instance {k : Type u} [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

theorem principalCurveDegree_normal_of_dominant
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    principalCurveDegree sC h = 0 := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  let F₀ := {x : rationalRegularLocus C h //
    f x.1 = (projectiveZeroPoint k : projectiveLine k)}
  letI : Finite F₀ := by
    change Finite {x : rationalRegularLocus C h //
      f x.1 = (projectiveZeroPoint k : projectiveLine k)}
    rw [← rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus
      C hC hnormal sC h hh]
    exact projectiveZeroFiber_finite f
  letI : Fintype F₀ := Fintype.ofFinite F₀
  let E₀ := positiveOrderEquivZeroFiber C hC hnormal sC h hh hdom
  letI : Fintype {x : C // 0 < C.ord h x} := Fintype.ofEquiv F₀ E₀.symm
  let F₁ := {x : rationalRegularLocus C h⁻¹ //
    f x.1 = (projectiveInfinityPoint k : projectiveLine k)}
  letI : Finite F₁ := by
    change Finite {x : rationalRegularLocus C h⁻¹ //
      f x.1 = (projectiveInfinityPoint k : projectiveLine k)}
    rw [← rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus
      C hC hnormal sC h hh]
    exact projectiveInfinityFiber_finite f
  letI : Fintype F₁ := Fintype.ofFinite F₁
  let E₁ := negativeOrderEquivInfinityFiber C hC hnormal sC h hh hdom
  letI : Fintype {x : C // C.ord h x < 0} := Fintype.ofEquiv F₁ E₁.symm
  have hsplit := weightedFinsum_eq_positive_sub_negative
    (fun x : C => C.ord h x) sC.residueDegree
    (finite_principal_order_support C h hh)
  have hposSum :
      (∑ x : {x : C // 0 < C.ord h x},
        (((C.ord h x.1).toNat * sC.residueDegree x.1 : ℕ) : ℚ)) =
      (positiveOrderWeightedNat C hC hnormal sC h hh hdom : ℚ) := by
    unfold positiveOrderWeightedNat
    rw [Nat.cast_sum]
  have hnegSum :
      (∑ x : {x : C // C.ord h x < 0},
        (((-C.ord h x.1).toNat * sC.residueDegree x.1 : ℕ) : ℚ)) =
      (negativeOrderWeightedNat C hC hnormal sC h hh hdom : ℚ) := by
    unfold negativeOrderWeightedNat
    rw [Nat.cast_sum]
    apply Finset.sum_congr (by ext x; simp)
    intro x hx
    rw [ord_inverse_eq_neg C h hh x.1]
  have hEq := positiveOrderWeightedNat_eq_negativeOrderWeightedNat
    C hC hnormal sC h hh hdom
  unfold principalCurveDegree curveWeilDegree
  rw [AlgebraicCycle.degree_apply]
  change (∑ᶠ x : C, (sC.residueDegree x : ℚ) * (C.ord h x : ℚ)) = 0
  rw [hsplit, hposSum, hnegSum, hEq]
  ring

/-- Principal divisors have degree zero on every proper normal integral
Noetherian curve over an arbitrary field, with no dominance or field
algebraic-closure hypothesis. -/
theorem principalCurveDegree_normal
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) :
    principalCurveDegree sC h = 0 := by
  by_cases hz : h = 0
  · subst h
    exact principalCurveDegree_zero sC
  letI : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  by_cases hglobal : ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = h
  · obtain ⟨a, ha⟩ := hglobal
    have hane : a ≠ 0 := by
      intro hae
      apply hz
      rw [← ha, hae, map_zero]
    rw [← ha]
    exact principalCurveDegree_globalRegular sC a hane
  · let f := rationalFunctionProjectiveMap C hC hnormal sC h hz
    letI : IsDominant f :=
      rationalFunctionProjectiveMap_isDominant_of_nonglobal
        C hC hnormal sC h hz hglobal
    have hdom : f (genericPoint C) = genericPoint (projectiveLine k) :=
      map_genericPoint_of_isDominant f
    exact principalCurveDegree_normal_of_dominant C hC hnormal sC h hz hdom

end Negativity
