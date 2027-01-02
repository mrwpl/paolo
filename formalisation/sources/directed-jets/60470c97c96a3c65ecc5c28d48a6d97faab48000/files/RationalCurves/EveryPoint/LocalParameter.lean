import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative

/-! A nonzero element in the kernel of a retraction onto the
coefficient field is transcendental in a domain. This does not
need separability. -/

universe u
namespace RationalCurves.EveryPoint
noncomputable section
open Polynomial

variable {F R : Type u} [Field F] [CommRing R] (s : R →+* F) (k : F →+* R)
    (t : R) (hk : s.comp k = RingHom.id _) (ht : s t = 0)

include hk ht in
theorem evaluates_at_mark : s.comp (eval₂RingHom k t) = constantCoeff := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [coe_eval₂RingHom]
    exact DFunLike.congr_fun hk a
  · simp [coe_eval₂RingHom,ht]

include hk ht in
theorem coordinate_injective [IsDomain R] (hne : t ≠ 0) :
    Function.Injective (eval₂RingHom k t) := by
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  generalize hn : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hc : p.coeff 0 = 0 := by
      change constantCoeff p = 0
      rw [← evaluates_at_mark s k t hk ht,RingHom.comp_apply,hp,map_zero]
    by_cases hd : p.natDegree = 0
    · exact (eq_C_of_natDegree_eq_zero hd).trans (by rw [hc,C_0])
    have he := X_mul_divX_add p
    rw [hc,C_0,add_zero] at he
    have hz : eval₂RingHom k t p.divX = 0 := by
      have ht' : eval₂RingHom k t X ≠ 0 := by simpa only [coe_eval₂RingHom,eval₂_X] using hne
      have hv := congrArg (eval₂RingHom k t) he
      rw [map_mul,hp] at hv
      exact (mul_eq_zero.mp hv).resolve_left ht'
    have hdiv := ih p.divX.natDegree (by
      rw [natDegree_divX_eq_natDegree_tsub_one]; omega) p.divX hz rfl
    rw [← he,hdiv,mul_zero]

end
end RationalCurves.EveryPoint
