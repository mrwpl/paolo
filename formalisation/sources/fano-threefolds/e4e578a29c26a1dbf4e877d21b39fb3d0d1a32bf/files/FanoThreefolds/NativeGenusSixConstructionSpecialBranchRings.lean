import FanoThreefolds.NativeGenusSixConstructionSpecialChartAlgebra
import StacksFrontier.AlgebraicGeometry.SemistableReduction.CyclicCover.ChartRingRegular

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

private theorem branch_quotient {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]
    (q : A) (z : S) (e : S ≃ₐ[A] AdjoinRoot (Polynomial.X^2-Polynomial.C q))
    (hz : e z = AdjoinRoot.root _) :
    algebraMap A S q = z^2 ∧
    ∃ b : A ⧸ Ideal.span {q} ≃+* S ⧸ Ideal.span {z},
      ∀ a : A, b (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A S a) := by
  let p := Polynomial.X^2 - Polynomial.C q
  let root := AdjoinRoot.root p
  have back : e.symm root = z := e.symm_apply_eq.mpr hz.symm
  have span : Ideal.span {z} = (Ideal.span {root}).map e.symm.toRingEquiv.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun a : S => Ideal.span {a}) back.symm
  let transfer := Ideal.quotientEquiv (Ideal.span {root}) (Ideal.span {z}) e.symm.toRingEquiv span
  let base := (Stacks.CyclicCover.quotRootEquiv q (by decide : (2:ℕ) ≠ 0)).symm
  constructor
  · apply e.injective
    rw [e.commutes, map_pow, hz]
    exact (Stacks.CyclicCover.root_pow_eq (n := 2) q).symm
  · refine ⟨base.trans transfer, fun a => ?_⟩
    have fromBase : base (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (AdjoinRoot.of p a) := rfl
    change transfer (base (Ideal.Quotient.mk _ a)) = _
    rw [fromBase]
    exact (Ideal.quotientEquiv_mk _ _ e.symm.toRingEquiv span _).trans
      (congrArg (Ideal.Quotient.mk (Ideal.span {z})) (e.symm.commutes a))

variable {k : Type u} [Field k] [CharZero k] {ι : Type*}
    (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)
    (hc : Square.vertexScalar F ≠ 0) (a : Fin 7)

/-- The actual squared vertex ratio is the pullback of the branch polynomial;
the restriction at its zero induces the quotient of the base by that branch. -/
theorem special_branch_chart :
    baseChartMap G F hc a (branchValue G F a) = vertexRatio G F a ^ 2 ∧
    ∃ e : sectionRing G a ⧸ Ideal.span {branchValue G F a} ≃+*
        sectionRing (fullForms G F) a.succ ⧸ Ideal.span {vertexRatio G F a},
      ∀ v : sectionRing G a, e (Ideal.Quotient.mk _ v) =
        Ideal.Quotient.mk _ (baseChartMap G F hc a v) := by
  letI := (baseChartMap G F hc a).toAlgebra
  exact branch_quotient (branchValue G F a) (vertexRatio G F a)
    (chartQuadraticAlgebra G F hc a) (chartQuadraticAlgebra_vertex G F hc a)

end FanoThreefolds.PanelE.GenusSix.DirectionChart
