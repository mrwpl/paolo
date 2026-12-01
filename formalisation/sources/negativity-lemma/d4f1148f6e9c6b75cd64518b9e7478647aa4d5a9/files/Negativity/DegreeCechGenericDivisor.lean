import Negativity.DegreeCechGenericChange
import Negativity.PrincipalCurveDegreeNormal

/-! The Weil divisor and degree attached to a pulled-back Cartier cocycle
relative to an arbitrary generic chart. Two choices differ by an actual
principal Weil divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

/-- The genuine codimension-one Weil divisor of a Cartier unit cocycle,
measured from an arbitrary chart at the curve's generic point. -/
def CartierPresentation.curveCechDivisorFrom
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    QWeilDivisor C := by
  let E : AlgebraicCycle C ℚ := {
    toFun := fun c => (P.curveCechOrderFrom i y₀ h₀ c : ℚ)
    supportWithinDomain' := by simp
    supportLocallyFiniteWithinDomain' := by
      intro z _
      let U : C.Opens := i ⁻¹ᵁ P.chart (i.base z)
      let hzU : i.base z ∈ P.chart (i.base z) := P.mem_chart (i.base z)
      let t : C.functionField :=
        P.transitionPullback i (genericPoint C) y₀ (i.base z) h₀
          (P.generic_mem_chart_of_mem i z (i.base z) hzU)
      refine ⟨(U : Set C), U.isOpen.mem_nhds hzU, ?_⟩
      apply (finite_principal_order_support_all C t).subset
      intro c hc
      rcases hc with ⟨hcU, hcE⟩
      have heq : P.curveCechOrderFrom i y₀ h₀ c = C.ord t c :=
        P.curveCechOrderFrom_eq_on_chart i y₀ h₀ (i.base z) hcU
      simp only [Function.mem_support, Set.mem_ofPred_eq, ne_eq] at hcE ⊢
      change (P.curveCechOrderFrom i y₀ h₀ c : ℚ) ≠ 0 at hcE
      exact fun hz => hcE (by simp [heq, hz]) }
  refine ⟨E, ?_⟩
  intro c hc
  by_contra hco
  have hz : P.curveCechOrderFrom i y₀ h₀ c = 0 :=
    C.ord_eq_zero_of_coheight_neq_one hco _
  change (P.curveCechOrderFrom i y₀ h₀ c : ℚ) ≠ 0 at hc
  exact hc (by simp [hz])

@[simp]
theorem CartierPresentation.curveCechDivisorFrom_apply
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) :
    ((P.curveCechDivisorFrom i y₀ h₀ : QWeilDivisor C) :
      AlgebraicCycle C ℚ) c = (P.curveCechOrderFrom i y₀ h₀ c : ℚ) := rfl

/-- Changing the generic chart changes the cycle by the principal divisor
of the transition rational function, not by an abstract degree correction. -/
theorem CartierPresentation.curveCechDivisorFrom_change
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ y₁ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (h₁ : i.base (genericPoint C) ∈ P.chart y₁) :
    P.curveCechDivisorFrom i y₀ h₀ =
      principalQWeilDivisor C
          (P.transitionPullback i (genericPoint C) y₀ y₁ h₀ h₁) +
        P.curveCechDivisorFrom i y₁ h₁ := by
  ext c
  simp only [curveCechDivisorFrom_apply, principalQWeilDivisor_apply]
  rw [P.curveCechOrderFrom_change i y₀ y₁ h₀ h₁ c]
  simp

/-- The weighted degree of the pulled-back Cartier cocycle on a normal
proper curve is independent of its generic trivialization. -/
theorem CartierPresentation.curveCechDivisorFrom_degree_independent
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ y₁ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (h₁ : i.base (genericPoint C) ∈ P.chart y₁) :
    curveWeilDegree sC (P.curveCechDivisorFrom i y₀ h₀) =
      curveWeilDegree sC (P.curveCechDivisorFrom i y₁ h₁) := by
  rw [P.curveCechDivisorFrom_change i y₀ y₁ h₀ h₁,
    curveWeilDegree_add]
  change principalCurveDegree sC
      (P.transitionPullback i (genericPoint C) y₀ y₁ h₀ h₁) +
      curveWeilDegree sC (P.curveCechDivisorFrom i y₁ h₁) = _
  rw [principalCurveDegree_normal C hC hnormal sC]
  simp

end Negativity
