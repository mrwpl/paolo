import RationalCurves.JetAlgebra.CharacterPolynomial

/-! A character of a based-jet algebra carries actual algebraic equations
to congruences for the polynomial representatives, preserving the specified
coefficient field. This is ring algebra, without a bend-and-break endpoint. -/

open Polynomial
universe u v
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {A B S : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing S]
  (ε : B →ₐ[A] A) (k : ℕ) (β : BasedJetAlgebra ε k →+* S)

theorem characterJet_scalar (a : A) :
    characterJet ε k β (algebraMap A B a) =
      Jets.reduce (k+1) (Polynomial.C (β (algebraMap A (BasedJetAlgebra ε k) a))) := by
  change Jets.push β (k+1) ((BasedJetAlgebra.universalJet ε k) (algebraMap A B a)) = _
  rw [(BasedJetAlgebra.universalJet ε k).commutes]
  change Jets.push β (k+1)
    (Jets.reduce (k+1) (Polynomial.C (algebraMap A (BasedJetAlgebra ε k) a))) = _
  rw [Jets.push_reduce,Polynomial.map_C]

theorem characterPolynomial_equation {I : Type v} (κ : S →+* A)
    (hβ : β.comp ((algebraMap A (BasedJetAlgebra ε k)).comp κ) = RingHom.id S)
    (w : I → B) (F : MvPolynomial I S)
    (heq : MvPolynomial.eval₂Hom ((algebraMap A B).comp κ) w F = 0) :
    Jets.reduce (k+1) (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => characterPolynomial ε k β (w i)) F) = 0 := by
  have hc : (characterJet ε k β).comp ((algebraMap A B).comp κ) =
      (Jets.reduce (k+1)).comp Polynomial.C := by
    apply RingHom.ext
    intro x
    change characterJet ε k β (algebraMap A B (κ x)) = Jets.reduce (k+1) (Polynomial.C x)
    rw [characterJet_scalar]
    have hx := congrArg (fun g : S →+* S => g x) hβ
    exact congrArg (fun y => Jets.reduce (k+1) (Polynomial.C y)) hx
  have he := congrArg (characterJet ε k β) heq
  rw [MvPolynomial.map_eval₂Hom,map_zero,hc] at he
  rw [MvPolynomial.map_eval₂Hom]
  simpa only [characterJet_reduce] using he

end
end RationalCurves.JetAlgebra
