import MMP.AlgebraicGeometry.Resolution.Surface.PointBlowupCurvePullback

open CategoryTheory AlgebraicGeometry
open MMP.Mori (Divisor inverseTransformDivisor inverseTransformPrimeDivisor)

universe u
namespace DelPezzo.BlowupCriterion

/-- A prime with an actual strict transform keeps its coefficient in the
strict transform of an effective divisor. For a nonempty effective divisor
the resulting native inverse transform is effective and nonzero. -/
theorem effective_inverseTransform_prime_weights {X Y : Scheme.{u}} (g : X ⟶ Y)
    (cover : ∀ P : MMP.Mori.PrimeDivisor Y,
      ∃ Q : MMP.Mori.PrimeDivisor X, inverseTransformPrimeDivisor g P = some Q)
    (a : MMP.Mori.PrimeDivisor Y →₀ ℕ) (ha : a ≠ 0) :
    let D : Divisor Y := a.sum fun P n => Finsupp.single P (n : ℤ)
    let W := inverseTransformDivisor g D
    ∃ T : MMP.Mori.PrimeDivisor Y → MMP.Mori.PrimeDivisor X,
      (∀ P, inverseTransformPrimeDivisor g P = some (T P)) ∧
      W = a.sum (fun P n => Finsupp.single (T P) (n : ℤ)) ∧
      (∀ P, W (T P) = (a P : ℤ)) ∧ 0 ≤ W ∧ W ≠ 0 := by
  classical
  choose T transform using cover
  let D : Divisor Y := a.sum fun P n => Finsupp.single P (n : ℤ)
  let W := inverseTransformDivisor g D
  have generic (P) : g (T P).genericPoint = P.genericPoint :=
    (MMP.Threefold.Resolution.map_genericPoint_of_inverseTransformPrimeDivisor_eq_some (transform P)).1
  have inj : Function.Injective T := by
    intro P Q h
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective <|
      (generic P).symm.trans ((congrArg (fun Z : MMP.Mori.PrimeDivisor X => g Z.genericPoint) h).trans
        (generic Q))
  have total : W = a.sum (fun P n => Finsupp.single (T P) (n : ℤ)) := by
    simp only [W, D, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun P _ =>
      MMP.Mori.inverseTransformDivisor_single_of_eq_some (transform P) (a P : ℤ)
  have coeff (P : MMP.Mori.PrimeDivisor Y) : W (T P) = (a P : ℤ) := by
    rw [total, Finsupp.sum_apply, Finsupp.sum_eq_single P]
    · exact Finsupp.single_eq_same
    · intro Q _ hQP
      exact Finsupp.single_eq_of_ne' (inj.ne hQP)
    · intro _
      simp
  refine ⟨T, transform, total, coeff, ?_, ?_⟩
  · intro Q
    change 0 ≤ W Q
    rw [total, Finsupp.sum_apply]
    apply Finset.sum_nonneg
    intro P _
    by_cases h : T P = Q <;> simp [Finsupp.single_apply, h]
  · intro hzero
    obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr ha
    have hv : (a P : ℤ) = 0 := (coeff P).symm.trans (congrArg (fun V : Divisor X => V (T P)) hzero)
    exact (Finsupp.mem_support_iff.mp hP) (by exact_mod_cast hv)

end DelPezzo.BlowupCriterion
