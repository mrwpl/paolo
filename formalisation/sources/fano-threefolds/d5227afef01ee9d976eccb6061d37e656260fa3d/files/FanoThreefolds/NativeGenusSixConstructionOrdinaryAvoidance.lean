import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

open MvPolynomial

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

variable {k : Type u} [Field k]

private theorem image_equation (f : Fin 10 → MvPolynomial (Fin 6 ⊕ Fin 3) k) :
    ∃ P : MvPolynomial (Fin 10) k, P ≠ 0 ∧ aeval f P = 0 := by
  classical
  by_contra miss
  let φ : MvPolynomial (Fin 10) k →ₐ[k] MvPolynomial (Fin 6 ⊕ Fin 3) k := aeval f
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro P h
    by_contra nz
    exact miss ⟨P,nz,h⟩
  have htr := trdeg_le_of_injective (R := k) φ inj
  rw [MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain] at htr
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_le] at htr
  exact (not_le_of_gt (by decide : Fintype.card (Fin 6 ⊕ Fin 3) < Fintype.card (Fin 10))) htr

/-- A finite union of polynomial images with nine parameters misses an actual
point of affine ten-space over the original infinite field. -/
theorem avoid_nine_parameter_images [Infinite k]
    (f : Fin 10 → Fin 10 → MvPolynomial (Fin 6 ⊕ Fin 3) k) :
    ∃ b : Fin 10 → k, ∀ (j : Fin 10) (x : Fin 6 ⊕ Fin 3 → k),
      b ≠ (fun i => eval x (f j i)) := by
  classical
  choose P nz van using (fun j => image_equation (f j))
  have prod : (∏ j, P j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => nz j
  obtain ⟨b,hb⟩ : ∃ b : Fin 10 → k, eval b (∏ j, P j) ≠ 0 := by
    by_contra! h
    exact prod (MvPolynomial.funext fun b => (h b).trans (map_zero (eval b)).symm)
  refine ⟨b,fun j x bad => ?_⟩
  apply hb
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [bad]
  exact (MvPolynomial.comp_aeval_apply (f j) (MvPolynomial.aeval x) (P j)).symm.trans
    ((congrArg (eval x) (van j)).trans (map_zero (eval x)))

end FanoThreefolds.PanelE.GenusSix.Ordinary
