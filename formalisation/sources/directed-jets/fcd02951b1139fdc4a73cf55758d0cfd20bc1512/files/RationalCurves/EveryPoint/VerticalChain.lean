import RationalCurves.EveryPoint.OverField
import RationalCurves.EulerRescaling
import Mathlib.RingTheory.Derivation.Basic

/-! Differentiate the generic polynomial only along the fibres.
The equations descend through the varying projective scalar by the
homogeneous Euler relation. -/

open Polynomial
universe u
namespace RationalCurves.EveryPoint
noncomputable section
variable {K L F : Type u} [Field K] [Field L] [Field F] [Algebra K F]
    (θ : L[X] →+* F) (D : Derivation K F F)
    (h : ∀ a : L, D (θ (C a)) = 0)

include h in
theorem vertical_chain (p : L[X]) :
    D (θ p) = θ (derivative p) * D (θ X) := by
  induction p using Polynomial.induction_on with
  | C a => rw [h,derivative_C,map_zero,zero_mul]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,
      map_mul θ _ X,map_mul θ (derivative _) X,D.leibniz,smul_eq_mul,smul_eq_mul,ih]
    ring

include h in
theorem vertical_form (ρ : K →+* L) (hρ : θ.comp (C.comp ρ) = algebraMap K F)
    {I : Type} [Fintype I] {e : ℕ} (ω : EulerForm K I e) (Q : I → L[X])
    (hω : form ρ ω Q = 0) (w : I → F) (c : F) (hc : c ≠ 0)
    (hw : ∀ j, θ (Q j) = c * w j) :
    ω.value (algebraMap K F) w (fun j => D (w j)) = 0 := by
  have he : ω.value (algebraMap K F) (θ ∘ Q) (fun j => D (θ (Q j))) = 0 := by
    have eq := congrArg (fun p => θ p * D (θ X)) hω
    simp only [form,map_sum,map_mul,MvPolynomial.map_eval₂Hom,hρ,
      map_zero,zero_mul,Finset.sum_mul,mul_assoc] at eq
    unfold EulerForm.value
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) eq
    exact congrArg (fun t => MvPolynomial.eval₂Hom (algebraMap K F) (θ ∘ Q) (ω.coeff i) * t)
      (vertical_chain θ D h (Q i))
  rw [show θ ∘ Q = fun j => c * w j from funext hw] at he
  simp only [hw] at he
  rw [ω.leibniz _ w c D (fun a b => by rw [D.leibniz,smul_eq_mul,smul_eq_mul])] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc)

end
end RationalCurves.EveryPoint
