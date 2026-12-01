import Negativity.CurveWeilDegree
import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegree

/-! The Stacks zero-cycle degree and Mathlib algebraic-cycle degree are the
same integer-valued weighted sum on a proper scheme over a field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Chow

namespace Negativity

universe u

theorem stacksCycleDegree_eq_algebraicCycleDegree
    {k : Type u} [Field k] {C : Scheme.{u}}
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (α : CycleGroup (fieldChowSituation k) sC 0) :
    cycleDegree (fieldChowSituation k) sC
        (default : (fieldChowSituation k).S) α =
      (letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace sC
       AlgebraicCycle.degree sC α.1) := by
  letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace sC
  have hdim : ∀ x : C, α.1 x ≠ 0 → sC.residueDegree x ≠ 0 →
      relativeDimension (fieldChowSituation k).dimensionFunction sC x =
        relativeDimension (fieldChowSituation k).dimensionFunction
          (𝟙 (fieldChowSituation k).S) (sC.base x) := by
    intro x hx _
    have hx0 :=
      (mem_cyclesOfDimension_iff_forall_point
        (fieldChowSituation k) sC 0 α.1).mp α.2 x hx
    rw [hx0, relativeDimension_id,
      fieldChowSituation_dimensionFunction_eq_zero]
  have hmap := AlgebraicCycle.degree_eq_map_of_unique sC
    (relativeDimension (fieldChowSituation k).dimensionFunction sC)
    (relativeDimension (fieldChowSituation k).dimensionFunction
      (𝟙 (fieldChowSituation k).S)) α.1 hdim
  change (AlgebraicCycle.map sC
    (relativeDimension (fieldChowSituation k).dimensionFunction sC)
    (relativeDimension (fieldChowSituation k).dimensionFunction
      (𝟙 (fieldChowSituation k).S)) α.1) default = _
  exact hmap.symm

theorem stacksCycleDegree_closedPoint_eq_algebraicCycleDegree
    {k : Type u} [Field k] {C : Scheme.{u}}
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (α : CycleGroup (fieldChowSituation k) sC 0) :
    cycleDegree (fieldChowSituation k) sC (IsLocalRing.closedPoint k) α =
      (letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace sC
       AlgebraicCycle.degree sC α.1) := by
  have hpt : (IsLocalRing.closedPoint k : (fieldChowSituation k).S) =
      (default : (fieldChowSituation k).S) := Subsingleton.elim _ _
  rw [hpt]
  exact stacksCycleDegree_eq_algebraicCycleDegree sC α

end Negativity
