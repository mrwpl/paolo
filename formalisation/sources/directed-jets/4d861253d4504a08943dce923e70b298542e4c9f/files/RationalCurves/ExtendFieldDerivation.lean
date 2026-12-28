import RationalCurves.ParameterSeparability
import Mathlib.RingTheory.Etale.Kaehler

/-! Extend a derivation on the function field of the reduced image
across a separable parametrization. -/

namespace RationalCurves.Extension
noncomputable section
open KaehlerDifferential
set_option backward.isDefEq.respectTransparency false

variable {K L F : Type*} [Field K] [Field L] [Field F]
  [Algebra K L] [Algebra K F] [Algebra L F] [IsScalarTower K L F]

theorem lift_derivation [Algebra.IsSeparable L F] (D : Derivation K L L) :
    ∃ D' : Derivation K F F, ∀ a : L,
      D' (algebraMap L F a) = algebraMap L F (D a) := by
  have : Algebra.FormallyEtale L F := Algebra.FormallyEtale.of_isSeparable L F
  let l := (KaehlerDifferential.isBaseChange_of_formallyEtale K L F).lift
    ((Algebra.linearMap L F).comp D.liftKaehlerDifferential)
  refine ⟨l.compDer (KaehlerDifferential.D K F),fun a => ?_⟩
  change l (KaehlerDifferential.D K F (algebraMap L F a)) = _
  rw [← KaehlerDifferential.map_D K K L F]
  unfold l
  rw [IsBaseChange.lift_eq,LinearMap.comp_apply,Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem lift_parameter [CharZero K] [Algebra L (RatFunc K)] [IsScalarTower K L (RatFunc K)]
    (hn : ∃ y : L, ∀ a : K, algebraMap L (RatFunc K) y ≠ algebraMap K (RatFunc K) a)
    (D : Derivation K L L) :
    ∃ D' : Derivation K (RatFunc K) (RatFunc K), ∀ a,
      D' (algebraMap L (RatFunc K) a) = algebraMap L (RatFunc K) (D a) := by
  have := separable_parameter hn
  exact lift_derivation D

end
end RationalCurves.Extension
