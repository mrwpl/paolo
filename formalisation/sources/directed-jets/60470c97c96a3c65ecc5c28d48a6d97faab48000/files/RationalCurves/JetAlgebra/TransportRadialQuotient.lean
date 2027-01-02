import RationalCurves.JetAlgebra.RadialAlgebra

/-! Transport the ambient radial kernel through an actual surjection.
The radial homomorphism and its compatibility are explicit inputs here;
constructing them for the actual cone jets remains a geometric obligation.
No description of every relation in the source kernel is needed. -/

open MvPolynomial
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {k b : ℕ}
  (s : ι → R) (π : MvPolynomial (Fin k × ι) R →ₐ[R] A)
  (ψ : A →ₐ[R] MvPolynomial (Fin b) R)
  (hcomp : ψ.toRingHom.comp π.toRingHom = radialEval k b s)

include hcomp

theorem mapped_radial_surjective (hbk : b ≤ k) (j : ι) (u : R) (hu : u*s j=1) :
    Function.Surjective ψ := by
  intro x
  obtain ⟨p,hp⟩ := radial_surjective s hbk j u hu x
  exact ⟨π p, (DFunLike.congr_fun hcomp p).trans hp⟩

theorem mapped_radial_kernel (hπ : Function.Surjective π)
    (hbk : b ≤ k) (j : ι) (u : R) (hu : u*s j=1) :
    RingHom.ker ψ.toRingHom = (highIdeal (R := R) (ι := ι) k b).map π.toRingHom ⊔
      (radialIdeal k b s).map π.toRingHom := by
  calc
    _ = ((RingHom.ker ψ.toRingHom).comap π.toRingHom).map π.toRingHom :=
      (Ideal.map_comap_of_surjective π.toRingHom hπ _).symm
    _ = _ := by rw [RingHom.comap_ker, hcomp, radial_kernel s hbk j u hu, Ideal.map_sup]

def mappedRadialQuotient (hπ : Function.Surjective π)
    (hbk : b ≤ k) (j : ι) (u : R) (hu : u*s j=1) :
    (A ⧸ ((highIdeal (R := R) (ι := ι) k b).map π.toRingHom ⊔
      (radialIdeal k b s).map π.toRingHom)) ≃ₐ[R] MvPolynomial (Fin b) R :=
  { (Ideal.quotEquivOfEq (mapped_radial_kernel s π ψ hcomp hπ hbk j u hu).symm).trans
      (ψ.toRingHom.quotientKerEquivOfSurjective (mapped_radial_surjective s π ψ hcomp hbk j u hu)) with
    commutes' r := by
      change ψ (algebraMap R A r) = algebraMap R (MvPolynomial (Fin b) R) r
      exact ψ.commutes r }

theorem mappedRadialQuotient_mk (hπ : Function.Surjective π)
    (hbk : b ≤ k) (j : ι) (u : R) (hu : u*s j=1) (x : A) :
    mappedRadialQuotient s π ψ hcomp hπ hbk j u hu (Ideal.Quotient.mk _ x) = ψ x := rfl

end
end RationalCurves.JetAlgebra
