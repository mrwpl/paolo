import Negativity.ProjectiveRationalChartSection
import Mathlib.RingTheory.Length

/-! Elementary local algebra for comparing a principal scheme-theoretic
fiber with the length of a principal quotient in a source local ring. -/

noncomputable section

namespace Negativity

/-- Under a scalar tower, extension of a principal target ideal is the
principal ideal of the image of its defining source section. -/
theorem principalFiberIdeal_map_tower
    (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (t : R) (s : S) (hs : algebraMap R S t = s) :
    (Ideal.span {t}).map (algebraMap R T) =
      Ideal.span {algebraMap S T s} := by
  rw [Ideal.map_span, Set.image_singleton]
  rw [← hs]
  exact congrArg (fun z : T => Ideal.span {z})
    (IsScalarTower.algebraMap_apply R S T t)

/-- The quotient modules in the two presentations of the same principal
fiber ideal have equal genuine module length. -/
theorem principalFiber_length_eq_sourceQuotient
    (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (t : R) (s : S) (hs : algebraMap R S t = s) :
    Module.length T (T ⧸ (Ideal.span {t}).map (algebraMap R T)) =
      Module.length T (T ⧸ Ideal.span {algebraMap S T s}) := by
  rw [principalFiberIdeal_map_tower R S T t s hs]

/-- Specialization to the actual localization of a source ring at a prime.
No regularity or DVR hypothesis is needed. -/
theorem principalFiber_length_atPrime
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (t : R) (s : S) (hs : algebraMap R S t = s)
    (q : Ideal S) [q.IsPrime] :
    Module.length (Localization.AtPrime q)
      (Localization.AtPrime q ⧸
        (Ideal.span {t}).map (algebraMap R (Localization.AtPrime q))) =
      Module.length (Localization.AtPrime q)
        (Localization.AtPrime q ⧸
          Ideal.span {algebraMap S (Localization.AtPrime q) s}) := by
  exact principalFiber_length_eq_sourceQuotient R S (Localization.AtPrime q)
    t s hs

/-- Principal-quotient length is invariant under a ring equivalence, even
when the coefficient ring used to measure length changes. -/
theorem principalQuotient_length_eq_of_ringEquiv
    (R S : Type*) [CommRing R] [CommRing S]
    (e : R ≃+* S) (r : R) :
    Module.length R (R ⧸ Ideal.span {r}) =
      Module.length S (S ⧸ Ideal.span {e r}) := by
  letI : Algebra R S := e.toRingHom.toAlgebra
  let E : R ≃ₐ[R] S :=
    AlgEquiv.ofBijective (Algebra.ofId R S) e.bijective
  have hI : Ideal.span {e r} = (Ideal.span {r}).map (E : R →+* S) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let Q : (R ⧸ Ideal.span {r}) ≃ₐ[R] (S ⧸ Ideal.span {e r}) :=
    Ideal.quotientEquivAlg _ _ E hI
  rw [Q.toLinearEquiv.length_eq]
  exact Module.length_eq_of_surjective e.surjective

end Negativity
