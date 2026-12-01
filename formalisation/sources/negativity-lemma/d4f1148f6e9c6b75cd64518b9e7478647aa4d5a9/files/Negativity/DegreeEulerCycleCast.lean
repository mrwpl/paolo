import Negativity.CurveWeilDegree

/-! Casting the coefficients of a compactly supported integer cycle to rational
coefficients commutes with its degree over a field. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

theorem algebraicCycle_degree_intCast
    {k : Type u} [Field k] {C : Scheme.{u}}
    (sC : C ⟶ Spec (.of k)) [CompactSpace C]
    (D : AlgebraicCycle C ℤ) :
    ((AlgebraicCycle.degree sC D : ℤ) : ℚ) =
      AlgebraicCycle.degree sC
        (Function.locallyFinsuppWithin.mapRange
          (fun n : ℤ => (n : ℚ)) (by simp) D) := by
  classical
  rw [AlgebraicCycle.degree_apply, AlgebraicCycle.degree_apply]
  have hfin : (Function.support fun x : C => sC.residueDegree x • D x).Finite :=
    D.finite_support.subset (by
      intro x hx hzero
      exact hx (by simp [hzero]))
  calc
    ((∑ᶠ x : C, sC.residueDegree x • D x : ℤ) : ℚ) =
        ∑ᶠ x : C, ((sC.residueDegree x • D x : ℤ) : ℚ) := by
      simpa only [Int.coe_castAddHom] using
        (Int.castAddHom ℚ).map_finsum hfin
    _ = ∑ᶠ x : C, sC.residueDegree x •
        (Function.locallyFinsuppWithin.mapRange
          (fun n : ℤ => (n : ℚ)) (by simp) D) x := by
      apply finsum_congr
      intro x
      simp only [Function.locallyFinsuppWithin.mapRange_apply]
      simp

end Negativity
