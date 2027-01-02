import RationalCurves.DifferentiateOverParameter
import RationalCurves.EulerRescaling
import RationalCurves.PolynomialRealisation

/-! Directed identities persist for every derivation of the parameter
field, and after cancellation of a nonzero variable projective scale. -/
open Polynomial
namespace RationalCurves.Extension
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] {e : ℕ}
variable (ω : EulerForm K I e) (P : I → K[X])
variable (D : Derivation K (RatFunc K) (RatFunc K))

theorem all_derivations (h : Jets.pfaff ω P = 0) :
    ω.value (algebraMap K (RatFunc K)) (algebraMap K[X] (RatFunc K) ∘ P)
      (fun i => D (algebraMap K[X] (RatFunc K) (P i))) = 0 := by
  let v := algebraMap K[X] (RatFunc K)
  have he : v.comp C = algebraMap K (RatFunc K) :=
    (IsScalarTower.algebraMap_eq K K[X] (RatFunc K)).symm
  have hp := congrArg (fun p => v p * D RatFunc.X) h
  simp only [Jets.pfaff, map_sum, map_mul, MvPolynomial.map_eval₂Hom, he,
    map_zero, zero_mul, Finset.sum_mul, mul_assoc] at hp
  simp only [EulerForm.value, chain_parameter]
  exact hp

theorem cancel_scale (h : Jets.pfaff ω P = 0)
    (w : I → RatFunc K) (c : RatFunc K) (hc : c ≠ 0)
    (hw : ∀ i, algebraMap K[X] (RatFunc K) (P i) = c * w i) :
    ω.value (algebraMap K (RatFunc K)) w (fun i => D (w i)) = 0 := by
  have hp := all_derivations ω P D h
  have he : (algebraMap K[X] (RatFunc K) ∘ P) = fun i => c * w i := funext hw
  rw [he] at hp
  simp only [hw] at hp
  rw [ω.leibniz _ w c D (fun a b => by rw [D.leibniz,smul_eq_mul,smul_eq_mul])] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
end
end RationalCurves.Extension
