import Negativity.DegreeSemanticQuotientLocalization
import Negativity.LocalFiberLengthBridge
import Mathlib.RingTheory.Length

/-! Localized branch quotient length and general quotient length transport. -/

noncomputable section

namespace Negativity

universe u

/-- The local length of a parameter quotient equals the length of the
corresponding quotient of the localized branch ring. -/
theorem quotientAtPrime_length_eq_localQuotient
    (B : Type u) [CommRing B] (I : Ideal B)
    (p : PrimeSpectrum (B ⧸ I)) :
    let q := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
    let S := Localization.AtPrime q.asIdeal
    let T := S ⧸ I.map (algebraMap B S)
    Module.length (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal) = Module.length S T := by
  let q := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
  let S := Localization.AtPrime q.asIdeal
  let T := S ⧸ I.map (algebraMap B S)
  let R := Localization.AtPrime p.asIdeal
  let e : R ≃+* T := quotientAtPrimeEquivLocalQuotient B I p
  letI : Algebra R T := e.toRingHom.toAlgebra
  let E : R ≃ₐ[R] T :=
    AlgEquiv.ofBijective (Algebra.ofId R T) e.bijective
  calc
    Module.length R R = Module.length R T := E.toLinearEquiv.length_eq
    _ = Module.length T T := Module.length_eq_of_surjective e.surjective
    _ = Module.length S T := (Module.length_eq_of_surjective
      (R := T) (S := S) Ideal.Quotient.mk_surjective).symm

theorem quotient_self_length_eq_ambient_length
    (R : Type u) [CommRing R] (I : Ideal R) :
    Module.length R (R ⧸ I) =
      Module.length (R ⧸ I) (R ⧸ I) := by
  haveI : IsScalarTower R (R ⧸ I) (R ⧸ I) :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact Module.length_eq_of_surjective (S := R) (R := R ⧸ I)
    (M := R ⧸ I) (fun x => Ideal.Quotient.mk_surjective x)

theorem ringEquiv_length_self_eq
    {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  letI : Algebra A B := e.toRingHom.toAlgebra
  haveI : IsScalarTower A B B := IsScalarTower.of_algebraMap_eq' rfl
  let φ : A ≃ₐ[A] B := AlgEquiv.ofBijective (Algebra.ofId A B) e.bijective
  calc
    Module.length A A = Module.length A B := φ.toLinearEquiv.length_eq
    _ = Module.length B B := Module.length_eq_of_surjective e.surjective

end Negativity
