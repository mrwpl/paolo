import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open MvPolynomial

universe u

namespace DelPezzo.PlaneConfiguration

variable {k : Type u} [Field k] (a : Fin 2 → k)

private noncomputable def firstJetRemainder (f : MvPolynomial (Fin 2) k) :=
  f - C (eval a f) - C (eval a (pderiv 0 f)) * (X 0 - C (a 0))
    - C (eval a (pderiv 1 f)) * (X 1 - C (a 1))

private theorem firstJetRemainder_mem (f : MvPolynomial (Fin 2) k) :
    firstJetRemainder a f ∈ RingHom.ker (eval a) ^ 2 := by
  let I := RingHom.ker (eval a)
  change firstJetRemainder a f ∈ I ^ 2
  induction f using MvPolynomial.induction_on with
  | C r => simp [firstJetRemainder, pderiv_C]
  | add f g hf hg =>
    have he : firstJetRemainder a (f + g) = firstJetRemainder a f + firstJetRemainder a g := by
      simp only [firstJetRemainder, map_add]
      ring
    rw [he]
    exact (I ^ 2).add_mem hf hg
  | mul_X f j hf =>
    have h0 : f - C (eval a f) ∈ I := by
      change eval a (f - C (eval a f)) = 0
      simp
    have h1 : X j - C (a j) ∈ I := by
      change eval a (X j - C (a j)) = 0
      simp
    have hp : (f - C (eval a f)) * (X j - C (a j)) ∈ I ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul h0 h1
    have he : firstJetRemainder a (f * X j) = C (a j) * firstJetRemainder a f +
        (f - C (eval a f)) * (X j - C (a j)) := by
      fin_cases j <;> simp [firstJetRemainder, pderiv_mul, pderiv_X, Pi.single_apply] <;> ring
    rw [he]
    exact (I ^ 2).add_mem ((I ^ 2).mul_mem_left _ hf) hp

/-- A polynomial vanishes to order at least two at a rational affine plane
point precisely when its value and both first partial derivatives vanish. -/
theorem mem_evalKer_sq_iff (f : MvPolynomial (Fin 2) k) :
    f ∈ RingHom.ker (eval a) ^ 2 ↔ eval a f = 0 ∧ ∀ j : Fin 2, eval a (pderiv j f) = 0 := by
  constructor
  · intro h
    rw [sq] at h
    refine Submodule.mul_induction_on (C := fun g => eval a g = 0 ∧
      ∀ j : Fin 2, eval a (pderiv j g) = 0) h ?_ ?_
    · intro f hf g hg
      change eval a f = 0 at hf
      change eval a g = 0 at hg
      exact ⟨by simp [hf, hg], fun j => by simp [pderiv_mul, hf, hg]⟩
    · intro f g hf hg
      exact ⟨by simp [hf.1, hg.1], fun j => by simp [hf.2 j, hg.2 j]⟩
  · rintro ⟨hf, hd⟩
    simpa only [firstJetRemainder, hf, hd, map_zero, zero_mul, sub_zero] using firstJetRemainder_mem a f

/-- The same test holds in any model of the local ring at this rational point. -/
theorem algebraMap_mem_maximalIdeal_sq_iff_evalJet
    (P : Ideal (MvPolynomial (Fin 2) k)) [P.IsMaximal] (hP : P = RingHom.ker (eval a))
    (S : Type*) [CommRing S] [Algebra (MvPolynomial (Fin 2) k) S]
    [IsLocalization.AtPrime S P] [IsLocalRing S] (f : MvPolynomial (Fin 2) k) :
    algebraMap (MvPolynomial (Fin 2) k) S f ∈ IsLocalRing.maximalIdeal S ^ 2 ↔
      eval a f = 0 ∧ ∀ j : Fin 2, eval a (pderiv j f) = 0 := by
  change f ∈ (IsLocalRing.maximalIdeal S ^ 2).under (MvPolynomial (Fin 2) k) ↔ _
  rw [IsLocalization.AtPrime.under_maximalIdeal_pow P S 2, hP]
  exact mem_evalKer_sq_iff a f

end DelPezzo.PlaneConfiguration
