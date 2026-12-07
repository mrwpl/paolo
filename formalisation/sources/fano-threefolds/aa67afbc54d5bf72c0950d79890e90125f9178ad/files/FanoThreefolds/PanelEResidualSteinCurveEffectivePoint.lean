import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass
import StacksFrontier.AlgebraicGeometry.Picard.CurveDegreeHom
import StacksFrontier.AlgebraicGeometry.Picard.DivisorSheafDegree

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)

namespace FanoThreefolds.PanelE

universe u

/-- A multiple of a single smooth closed point realizes every natural degree on
the original proper integral curve. The exhibited section is the canonical one. -/
theorem exists_effective_pointMultiple_of_degree {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (p : C ⟶ Spec (.of k)) [IsProper p] [IsCurve k p]
    (dim : topologicalKrullDim C ≤ 1) (n : ℕ) :
    ∃ (x : C) (closed : IsClosed ({x} : Set C)),
      let P := Scheme.IdealSheafData.vanishingIdeal (⟨{x}, closed⟩ : Closeds C)
      ∃ cart : IsEffectiveCartierDivisor P, letI := cart
      invertibleCurveDegree k p dim (divisorSheaf (P ^ n)) = (n : ℤ) ∧
        Stacks.Divisors.divisorSheafGlobalSection (P ^ n) ≠ 0 := by
  letI : IsIntegral C := (inferInstance : IsCurve k p).toIsIntegral
  obtain ⟨x, _, smooth, closed⟩ := exists_closedPoint_smoothAt_mem k p isOpen_univ Set.univ_nonempty
  let P := Scheme.IdealSheafData.vanishingIdeal (⟨{x}, closed⟩ : Closeds C)
  letI cart : IsEffectiveCartierDivisor P := isEffectiveCartierDivisor_vanishingIdeal_of_smoothAt k p closed smooth
  letI : IsIntegral P.subscheme := isIntegral_subscheme_vanishingIdeal closed
  have one : invertibleCurveDegree k p dim (divisorSheaf P) = 1 :=
    (invertibleCurveDegree_divisorSheaf_eq_finrank_globalSections k p dim P).trans
      (by exact_mod_cast finrank_globalSections_eq_one k (P.subschemeι ≫ p))
  let degree := invertibleCurveDegreeHom k p dim
  have eval (B : C.IdealSheafData) [IsEffectiveCartierDivisor B] :
      degree (Stacks.Divisors.picardClass B) = invertibleCurveDegree k p dim (divisorSheaf B) :=
    invertibleCurveDegreeHom_picardClass k p dim (Stacks.Divisors.invertibleSheaf' B)
      (Stacks.Divisors.isInvertible_invertibleSheaf_picard B)
  refine ⟨x, closed, cart, ?_, divisorSheafGlobalSection_ne_zero (P ^ n)⟩
  calc
    invertibleCurveDegree k p dim (divisorSheaf (P ^ n)) = degree (Stacks.Divisors.picardClass (P ^ n)) :=
      (eval (P ^ n)).symm
    _ = (n : ℤ) • degree (Stacks.Divisors.picardClass P) :=
      (congrArg degree (Stacks.Divisors.picardClass_pow P n)).trans (map_zsmul degree (n : ℤ) _)
    _ = (n : ℤ) := by rw [eval P, one, Int.zsmul_eq_mul, mul_one]

end FanoThreefolds.PanelE
