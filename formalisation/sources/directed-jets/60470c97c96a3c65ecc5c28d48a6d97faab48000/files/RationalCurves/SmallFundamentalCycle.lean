import RationalCurves.ZeroSupportCount
import RationalCurves.EffectiveCurveDegree
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.LineGenericCoordinates
import MiyaokaMori.AlgebraicGeometry.Chow.Cycles.IdealSheafCycleApply

/-! Multiplicities of zero-dimensional schemes. The unit-stalk
comparison adapts Stacks0bes.length_unit_stalk_toNat_eq from frenzymath,
MiyaokaMori 19bb10861c147ef393d002cdb03489130b653880, Apache-2.0. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

open AlgebraicGeometry.Intersection
variable {X : Scheme.{u}} [IsNoetherian X] (hX : topologicalKrullDim X ≤ 0)

include hX in
theorem small_univ : topologicalKrullDim (Set.univ : Set X) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
  rw [IsHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ X)
    (Homeomorph.Set.univ X).isHomeomorph]
  exact hX

include hX in
theorem small_dimension (x : X) : pointClosureDimension X x = ((0 : ℕ) : WithBot ℕ∞) :=
  (pointClosureDimension_eq_topologicalKrullDim_closure X x).trans
    (height_zero isClosed_univ (small_univ hX) x trivial)

include hX in
theorem small_generic (x : X) : x ∈ genericPoints X := by
  show closure ({x} : Set X) ∈ irreducibleComponents X
  refine ⟨isIrreducible_singleton.closure, fun t ht hsub => ?_⟩
  have hg : IsGenericPoint ht.genericPoint (closure t) := ht.isGenericPoint_genericPoint_closure
  have e : ht.genericPoint = x := eq_of_specializes_of_dim_closure_eq isClosed_univ
    (small_univ hX) (height_zero isClosed_univ (small_univ hX) x trivial) trivial
    (hg.specializes (subset_closure (hsub (subset_closure rfl))))
  exact subset_closure.trans (hg.def.symm.trans (by rw [e])).le

include hX in
theorem small_points : ∃ s : Finset X, ∀ x : X, x ∈ s := by
  classical
  let h := finite_setOf_dim_closure_eq isClosed_univ (small_univ hX)
  exact ⟨h.toFinset,fun x => h.mem_toFinset.mpr ⟨trivial,
    height_zero isClosed_univ (small_univ hX) x trivial⟩⟩

include hX in
theorem small_coeff (x : X) :
    X.fundamentalCycle 0 x = (mult (SheafOfModules.unit X.ringCatSheaf) x : ℤ) := by
  classical
  change (if pointClosureDimension X x = ((0 : ℕ) : WithBot ℕ∞) then
    integralFundamentalMultiplicity X x else 0) = _
  rw [if_pos (small_dimension hX x),← Int.toNat_of_nonneg (integralFundamentalMultiplicity_nonneg X x)]
  congr 1
  unfold integralFundamentalMultiplicity mult
  rw [Int.toNat_natCast, ENat.lift_eq_toNat_of_lt_top, fundamentalMultiplicity_of_generic X x
    (small_generic hX x)]
  unfold stalkLength
  congr 1
  letI := Scheme.Modules.moduleStalkModule X (SheafOfModules.unit X.ringCatSheaf) x
  exact (Divisors.LineGenericCoordinates.unitStalkLinearEquiv X x).length_eq.symm

end
end RationalCurves.Positivity
