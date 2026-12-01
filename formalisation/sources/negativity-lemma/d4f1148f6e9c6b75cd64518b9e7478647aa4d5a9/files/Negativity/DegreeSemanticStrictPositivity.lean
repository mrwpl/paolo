import Negativity.DegreeSemanticQCartierCurveIdentity
import Negativity.DegreeSemanticClosedResidueAlgebra
import Negativity.FiniteMapDegreeSemanticFiberCodim

/-! Strict positivity of the degree of an effective divisor with a
nonzero coefficient on a proper integral curve, including singular
curves and arbitrary ground fields. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem curveWeilDegree_pos_of_effective_at
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (D : QWeilDivisor C) (hD : Effective D)
    (x : C) (hx : 0 < ((D : AlgebraicCycle C ℚ) x)) :
    0 < curveWeilDegree sC D := by
  have hxco : coheight x = 1 := D.property hx.ne'
  have hxne : x ≠ genericPoint C :=
    coheight_one_ne_genericPoint C x hxco
  have hxres : 0 < sC.residueDegree x :=
    proper_curve_residueDegree_pos_of_ne_genericPoint sC hC x hxne
  letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace sC
  have hf : (Function.support (fun y : C =>
      sC.residueDegree y • ((D : AlgebraicCycle C ℚ) y))).Finite := by
    apply (D : AlgebraicCycle C ℚ).finite_support.subset
    intro y hy
    intro hz
    exact hy (by simp [hz])
  unfold curveWeilDegree
  apply finsum_pos (fun y => nsmul_nonneg (hD y) (sC.residueDegree y))
    ⟨x, nsmul_pos hx (Nat.ne_of_gt hxres)⟩ hf

theorem qCartierAssociatedNormalizedDegree_id_pos_of_effective_at
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (D : QWeilDivisor C) (hD : IsQCartier D)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) (heff : Effective D)
    (x : C) (hx : 0 < ((D : AlgebraicCycle C ℚ) x)) :
    0 < qCartierAssociatedNormalizedDegree D hD (𝟙 C) sC hC := by
  rw [qCartierAssociatedNormalizedDegree_id_eq_weilDegree D hD sC hC]
  exact curveWeilDegree_pos_of_effective_at sC hC D heff x hx

theorem curveWeilDegree_pos_of_effective_ne_zero
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (D : QWeilDivisor C) (heff : Effective D) (hne : D ≠ 0) :
    0 < curveWeilDegree sC D := by
  have hex : ∃ x : C, ((D : AlgebraicCycle C ℚ) x) ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne
    ext x
    exact hall x
  obtain ⟨x, hx⟩ := hex
  exact curveWeilDegree_pos_of_effective_at sC hC D heff x
    (lt_of_le_of_ne (heff x) hx.symm)

theorem qCartierAssociatedNormalizedDegree_id_pos_of_effective_ne_zero
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (D : QWeilDivisor C) (hD : IsQCartier D)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) (heff : Effective D) (hne : D ≠ 0) :
    0 < qCartierAssociatedNormalizedDegree D hD (𝟙 C) sC hC := by
  rw [qCartierAssociatedNormalizedDegree_id_eq_weilDegree D hD sC hC]
  exact curveWeilDegree_pos_of_effective_ne_zero sC hC D heff hne

end Negativity
