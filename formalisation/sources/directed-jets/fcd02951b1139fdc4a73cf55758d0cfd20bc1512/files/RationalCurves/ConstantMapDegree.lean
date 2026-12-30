import RationalCurves.PositiveDegreeAmple
import RationalCurves.CoordinatePullback

/-! A nonzero pulled-back degree detects the generic point of the base.
The coheight argument adapts AlgebraicGeometry/Chow/IntersectionNumber/
DegreeZeroIffConstant.lean from MiyaokaMori,
19bb10861c147ef393d002cdb03489130b653880 (frenzymath, Apache-2.0). -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3600

open TopologicalSpace

theorem closed_off_generic {C : Scheme.{u}} [IsIntegral C] (hc : topologicalKrullDim C = 1)
    {x : C} (hx : x ≠ genericPoint C) : IsClosed ({x} : Set C) := by
  apply isClosed_singleton_of_coheight_eq_one hc.le x
  let _ : PartialOrder C := specializationOrder C
  have hdim : Order.krullDim C = 1 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := C))]
    exact hc
  have hlt : x < genericPoint C := lt_of_le_of_ne
    (Scheme.le_iff_specializes.mpr (genericPoint_specializes x)) hx
  exact le_antisymm (WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim x).trans hdim.le))
    (le_trans le_add_self (Order.coheight_add_one_le hlt))

variable {K : Type u} [Field K] (R : AlgebraicGeometry.Proj.SchemeOver K)
    [IsIntegral R.scheme] [IsNoetherian R.scheme] [IsProper R.toBase]
    (hd : topologicalKrullDim R.scheme ≤ 1) {C : Scheme.{u}}
    (g : R.scheme ⟶ C) (L : C.Modules) [L.IsLineBundle]

theorem constant_zero (c : C) (hc : ∀ x, g x = c) : along R hd g L = 0 := by
  obtain ⟨U,hu,s,hs⟩ := exists_frame L c
  have ht : ⊤ ≤ g ⁻¹ᵁ U := by
    intro x _
    change g x ∈ U
    rwa [hc]
  have hv := Cone.frame_on L ht hs
  exact (congr R hd _ _ hv.topTrivialization.symm).trans (unit_zero R hd)

theorem generic_of_degree [IsIntegral C] (hc : topologicalKrullDim C = 1)
    (h : along R hd g L ≠ 0) : g (genericPoint R.scheme) = genericPoint C := by
  by_contra ne
  have ht := closed_off_generic hc ne
  apply h
  apply constant_zero R hd g L (g (genericPoint R.scheme))
  intro x
  have hy : g x ∈ closure ({g (genericPoint R.scheme)} : Set C) :=
    specializes_iff_mem_closure.mp ((genericPoint_specializes x).map g.continuous)
  rw [ht.closure_eq] at hy
  exact hy

theorem dominant_of_degree [IsIntegral C] (hc : topologicalKrullDim C = 1)
    (h : along R hd g L ≠ 0) : IsDominant g := by
  rw [isDominant_iff,denseRange_iff_closure_range]
  exact Set.eq_univ_of_univ_subset ((genericPoint_closure C).symm.le.trans
    (closure_mono (Set.singleton_subset_iff.mpr
      ⟨_,generic_of_degree R hd g L hc h⟩)))

end
end RationalCurves.CurveDegree
