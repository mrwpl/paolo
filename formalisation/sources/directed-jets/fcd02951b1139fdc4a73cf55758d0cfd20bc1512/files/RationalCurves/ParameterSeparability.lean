import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Etale.Field

/-! Nonconstant field inclusions in K(t) are algebraic. Only the
passage from algebraicity to separability uses characteristic zero. -/

open IntermediateField
open scoped IntermediateField RatFunc
namespace RationalCurves.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [Algebra L (RatFunc K)] [IsScalarTower K L (RatFunc K)]

theorem algebraic_parameter
    (hn : ∃ y : L, ∀ a : K, algebraMap L (RatFunc K) y ≠ algebraMap K (RatFunc K) a) :
    Algebra.IsAlgebraic L (RatFunc K) := by
  let g := IsScalarTower.toAlgHom K L (RatFunc K)
  let E := g.fieldRange
  have ht : E ≠ ⊥ := by
    obtain ⟨y,hy⟩ := hn
    have hm : g y ∈ E := ⟨y,rfl⟩
    intro h
    rw [h] at hm
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp hm
    exact hy a ha.symm
  have : Algebra.IsAlgebraic E E⟮(RatFunc.X : RatFunc K)⟯ :=
    isAlgebraic_adjoin_simple (RatFunc.IntermediateField.isAlgebraic_X ht).isIntegral
  have : Algebra.IsAlgebraic E (RatFunc K) := (RatFunc.IntermediateField.adjoinXEquiv E).isAlgebraic
  letI : Algebra L E := g.equivFieldRange.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower L E (RatFunc K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic L E := by
    constructor
    intro x
    obtain ⟨y,rfl⟩ := g.equivFieldRange.surjective x
    exact isAlgebraic_algebraMap (A := E) y
  exact Algebra.IsAlgebraic.trans L E (RatFunc K)

theorem separable_parameter [CharZero K]
    (hn : ∃ y : L, ∀ a : K, algebraMap L (RatFunc K) y ≠ algebraMap K (RatFunc K) a) :
    Algebra.IsSeparable L (RatFunc K) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have := algebraic_parameter hn
  infer_instance

end
end RationalCurves.Extension
