import RationalCurves.ParameterDerivation
import RationalCurves.ExtendFieldDerivation

/-! The parameter is separable in characteristic zero. Every extended derivation tests the directed identity on the affine ratios. -/
open Polynomial
namespace RationalCurves
open Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K L I : Type*} [Field K] [Field L] [Algebra K L]
  [Algebra L (RatFunc K)] [IsScalarTower K L (RatFunc K)] [Fintype I] {e : ℕ}

theorem descended_parameter_test [CharZero K]
    (hn : ∃ y : L, ∀ a : K, algebraMap L (RatFunc K) y ≠ algebraMap K (RatFunc K) a)
    (D : Derivation K L L) (ω : EulerForm K I e) (P : I → K[X])
    (h : (∑ i, MvPolynomial.eval₂Hom C P (ω.coeff i) * derivative (P i)) = 0)
    (w : I → RatFunc K) (c : RatFunc K) (hc : c ≠ 0)
    (hw : ∀ i, algebraMap K[X] (RatFunc K) (P i) = c * w i) :
    ∃ D' : Derivation K (RatFunc K) (RatFunc K),
      (∀ a, D' (algebraMap L (RatFunc K) a) = algebraMap L (RatFunc K) (D a)) ∧
      (∑ i, MvPolynomial.eval₂Hom (algebraMap K (RatFunc K)) w
        (ω.coeff i) * D' (w i)) = 0 := by
  obtain ⟨D', he⟩ := lift_parameter hn D
  exact ⟨D',he,cancel_scale ω P D' h w c hc hw⟩

#check descended_parameter_test
#check Extension.separable_parameter
#print axioms Extension.algebraic_parameter
#print axioms Extension.separable_parameter
#print axioms Extension.lift_derivation
#print axioms Extension.lift_parameter
#print axioms Extension.chain_parameter
#print axioms Extension.all_derivations
#print axioms Extension.cancel_scale
#print axioms descended_parameter_test
end
end RationalCurves
