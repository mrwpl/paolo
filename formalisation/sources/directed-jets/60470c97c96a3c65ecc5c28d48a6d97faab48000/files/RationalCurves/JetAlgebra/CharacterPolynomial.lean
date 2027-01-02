import RationalCurves.EtaleChartBaseChange
import MiyaokaMori.Paper.S2WeightedJets.Jets.BasedJetAlgebra

/-! Polynomial reification of a character of the actual based-jet algebra.
The polynomial consists of its actual Hasse--Schmidt coefficients. It
represents the universal jet after applying the character, and vanishing
of high coefficients bounds its actual polynomial degree. -/

open Polynomial
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
variable {A B S : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing S]
  (ε : B →ₐ[A] A) (k : ℕ) (β : BasedJetAlgebra ε k →+* S)

def characterPolynomial (a : B) : Polynomial S :=
  Jets.truncate (k+1) (fun n => β (BasedJetAlgebra.coeffClass ε k n a))

theorem characterPolynomial_coeff (a : B) (n : ℕ) (hn : n ≤ k) :
    (characterPolynomial ε k β a).coeff n = β (BasedJetAlgebra.coeffClass ε k n a) := by
  simp only [characterPolynomial,Jets.coeff_truncate,if_pos (Nat.lt_succ_of_le hn)]

theorem characterPolynomial_degree (a : B) : (characterPolynomial ε k β a).natDegree ≤ k :=
  Jets.truncate_bound _

theorem characterPolynomial_constant (a : B) :
    (characterPolynomial ε k β a).coeff 0 = β (algebraMap A (BasedJetAlgebra ε k) (ε a)) := by
  rw [characterPolynomial_coeff ε k β a 0 (Nat.zero_le k),BasedJetAlgebra.coeffClass_zero_order]
  rfl

def characterJet : B →+* Jets.Trunc S (k+1) :=
  (Jets.push β (k+1)).comp (BasedJetAlgebra.universalJet ε k).toRingHom

theorem characterJet_reduce (a : B) :
    characterJet ε k β a = Jets.reduce (k+1) (characterPolynomial ε k β a) := by
  change Jets.push β (k+1) (Jets.reduce (k+1)
    (Jets.truncate (k+1) (fun n => BasedJetAlgebra.coeffClass ε k n a))) =
      Jets.reduce (k+1) (characterPolynomial ε k β a)
  rw [Jets.push_reduce]
  apply congrArg (Jets.reduce (k+1))
  ext n
  simp only [Polynomial.coeff_map,characterPolynomial,Jets.coeff_truncate]
  split_ifs <;> simp

theorem characterPolynomial_cutoff (a : B) (b : ℕ)
    (hcut : ∀ n : ℕ, b < n → n ≤ k → β (BasedJetAlgebra.coeffClass ε k n a) = 0) :
    (characterPolynomial ε k β a).natDegree ≤ b := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases hk : n ≤ k
  · rw [characterPolynomial_coeff ε k β a n hk]
    exact hcut n hn hk
  · simp only [characterPolynomial,Jets.coeff_truncate,if_neg (by omega : ¬ n < k+1)]

end
end RationalCurves.JetAlgebra
