import Negativity.Projectivity
import StacksFrontier.AlgebraicGeometry.Chow.FirstChernClass.WeilDivisorCycle
import StacksFrontier.AlgebraicGeometry.Divisors.PrimeDivisor

/-! The installed Stacks package has two independently named scheme-level
prime-divisor implementations with the same geometric data. This file
compares them so the meromorphic-section divisor can be read by its cycle API. -/

noncomputable section

open AlgebraicGeometry TopologicalSpace

namespace Negativity

universe u

def oldPrimeToNew {Y : Scheme.{u}} (Z : AlgebraicGeometry.PrimeDivisor Y) :
    Stacks.Divisors.PrimeDivisor Y :=
  ⟨Z.idealSheaf, Z.integral, Z.codimension_one⟩

def newPrimeToOld {Y : Scheme.{u}} (Z : Stacks.Divisors.PrimeDivisor Y) :
    AlgebraicGeometry.PrimeDivisor Y :=
  ⟨Z.idealSheaf, Z.integral, Z.codimension_one⟩

def primeDivisorEquiv {Y : Scheme.{u}} :
    AlgebraicGeometry.PrimeDivisor Y ≃ Stacks.Divisors.PrimeDivisor Y where
  toFun := oldPrimeToNew
  invFun := newPrimeToOld
  left_inv := by intro Z; cases Z; rfl
  right_inv := by intro Z; cases Z; rfl

/-- Convert the older Stacks Weil-divisor family to the newer Chow family's
definition by reindexing over the structurally identical prime divisors. -/
def oldWeilToNew {Y : Scheme.{u}} (D : AlgebraicGeometry.WeilDivisor Y) :
    Stacks.Divisors.WeilDivisor Y := by
  let e : AlgebraicGeometry.PrimeDivisor Y ≃ Stacks.Divisors.PrimeDivisor Y :=
    primeDivisorEquiv
  refine ⟨fun Z => D.val (e.symm Z), ?_⟩
  intro x
  obtain ⟨U, hU, hfin⟩ := D.property x
  refine ⟨U, hU, (hfin.image e).subset ?_⟩
  intro Z hZ
  refine ⟨e.symm Z, ?_, e.apply_symm_apply Z⟩
  have hsupp : (e.symm Z).support = Z.support := rfl
  simpa only [Set.mem_ofPred_eq, hsupp] using hZ

@[simp]
theorem oldWeilToNew_apply_oldPrimeToNew {Y : Scheme.{u}}
    (D : AlgebraicGeometry.WeilDivisor Y) (Z : AlgebraicGeometry.PrimeDivisor Y) :
    (oldWeilToNew D).val (oldPrimeToNew Z) = D.val Z := by
  simp [oldWeilToNew, primeDivisorEquiv, oldPrimeToNew, newPrimeToOld]

@[simp]
theorem oldPrimeToNew_genericPoint {Y : Scheme.{u}}
    (Z : AlgebraicGeometry.PrimeDivisor Y) :
    (oldPrimeToNew Z).genericPoint = Z.genericPoint := rfl

end Negativity
