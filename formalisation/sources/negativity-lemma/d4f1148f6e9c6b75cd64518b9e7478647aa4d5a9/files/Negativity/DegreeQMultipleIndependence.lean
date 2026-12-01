import Negativity.DegreePresentationCechComparison
import Negativity.DegreePullbackUnitPowers

/-! Common-multiple comparison for the genuine pulled Cartier cocycle.
This is the choice-independence step for a Q-Cartier rational divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Transport a genuine Cartier presentation along equality of its
underlying Weil divisor. All local equations and units remain unchanged. -/
def CartierPresentation.ofEq
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D E : QWeilDivisor Y} (P : CartierPresentation D) (h : D = E) :
    CartierPresentation E where
  chart := P.chart
  mem_chart := P.mem_chart
  equation := P.equation
  equation_ne_zero := P.equation_ne_zero
  order_eq := by
    intro y z hz
    rw [← h]
    exact P.order_eq y z hz
  transition := P.transition

theorem CartierPresentation.ofEq_curveCechDivisorFrom
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D E : QWeilDivisor Y} (P : CartierPresentation D) (h : D = E)
    (i : C ⟶ Y) (y₀ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    (P.ofEq h).curveCechDivisorFrom i y₀ h₀ =
      P.curveCechDivisorFrom i y₀ h₀ := by
  ext c
  rfl

/-- Presentations of possibly different positive multiples of one
Q-Cartier divisor determine the same rational degree on a proper normal
integral curve. No extra hypothesis on the Weil divisor is introduced. -/
theorem qCartier_curveCechDegree_cross_multiple
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y}
    (hnormalY : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (n m : ℕ)
    (P : CartierPresentation (n • D))
    (Q : CartierPresentation (m • D))
    (i : C ⟶ Y)
    (hC : Order.krullDim C = 1)
    (hnormalC : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ z₀ : Y)
    (hP₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (hQ₀ : i.base (genericPoint C) ∈ Q.chart z₀) :
    (m : ℚ) * curveWeilDegree sC (P.curveCechDivisorFrom i y₀ hP₀) =
      (n : ℚ) * curveWeilDegree sC (Q.curveCechDivisorFrom i z₀ hQ₀) := by
  have hD : n • (m • D) = m • (n • D) := by
    simp only [smul_smul]
    rw [mul_comm]
  let Q' : CartierPresentation (m • (n • D)) := (Q.nsmul n).ofEq hD
  have hdegree := (P.nsmul m).cross_cech_degree_eq hnormalY Q' i
    hC hnormalC sC y₀ z₀ hP₀ hQ₀
  rw [P.nsmul_curveCechDegreeFrom m i sC y₀ hP₀] at hdegree
  change _ = curveWeilDegree sC
    (((Q.nsmul n).ofEq hD).curveCechDivisorFrom i z₀ hQ₀) at hdegree
  rw [(Q.nsmul n).ofEq_curveCechDivisorFrom hD i z₀ hQ₀,
    Q.nsmul_curveCechDegreeFrom n i sC z₀ hQ₀] at hdegree
  simpa only [nsmul_eq_mul] using hdegree

/-- Dividing by the positive Cartier index removes every presentation and
index choice on a normal proper integral curve. -/
theorem qCartier_curveCechDegree_ratio_independent
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y}
    (hnormalY : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (P : CartierPresentation (n • D))
    (Q : CartierPresentation (m • D))
    (i : C ⟶ Y)
    (hC : Order.krullDim C = 1)
    (hnormalC : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ z₀ : Y)
    (hP₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (hQ₀ : i.base (genericPoint C) ∈ Q.chart z₀) :
    curveWeilDegree sC (P.curveCechDivisorFrom i y₀ hP₀) / (n : ℚ) =
      curveWeilDegree sC (Q.curveCechDivisorFrom i z₀ hQ₀) / (m : ℚ) := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  apply (div_eq_div_iff hn0 hm0).2
  have h := qCartier_curveCechDegree_cross_multiple hnormalY n m P Q i
    hC hnormalC sC y₀ z₀ hP₀ hQ₀
  linear_combination h

end Negativity
