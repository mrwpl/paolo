import Negativity.CurveAffineDimension
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization

/-! Dimension control for an integral Noether-normalization tower. -/

noncomputable section

namespace Negativity

universe u v

/-- An injective integral extension of domains cannot lower a one-dimensional
bound on Krull dimension. The proof lifts a prime and contracts its maximality. -/
theorem krullDimLE_one_of_integral_injective
    {R : Type u} {S : Type v}
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S]
    [Ring.KrullDimLE 1 S]
    (hinj : Function.Injective (algebraMap R S)) :
    Ring.KrullDimLE 1 R := by
  apply (Ring.krullDimLE_one_iff_of_noZeroDivisors).mpr
  intro p hp hpprime
  letI : p.IsPrime := hpprime
  have hker : RingHom.ker (algebraMap R S) ≤ p := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨Q, hQ, hunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain p hker
  letI : Q.IsPrime := hQ
  have hQne : Q ≠ ⊥ := by
    intro hbot
    have hcomap : (⊥ : Ideal S).under R = ⊥ := by
      rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).mp hinj
    rw [hbot, hcomap] at hunder
    exact hp hunder.symm
  have hQmax : Q.IsMaximal := Ideal.IsPrime.isMaximal_of_ne_bot hQ hQne
  have hpmax : (Q.under R).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  rwa [hunder] at hpmax

/-- Integral extensions of domains preserve the upper bound of dimension one.
Incomparability rules out a nonzero prime above the generic point. -/
theorem krullDimLE_one_of_integral
    {R : Type u} {S : Type v}
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S]
    [Ring.KrullDimLE 1 R] : Ring.KrullDimLE 1 S := by
  apply (Ring.krullDimLE_one_iff_of_noZeroDivisors).mpr
  intro q hq hqprime
  letI : q.IsPrime := hqprime
  have hp : (q.under R).IsPrime := inferInstance
  have hpne : q.under R ≠ ⊥ :=
    Ideal.IsIntegral.under_ne_bot R hq
  have hpmax : (q.under R).IsMaximal :=
    Ideal.IsPrime.isMaximal_of_ne_bot hp hpne
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under q hpmax

/-- Dimension control for each integral-closure chart of a normalized curve;
finiteness of the integral closure is not required. -/
theorem integralClosure_krullDimLE_one
    (R : Type u) (K : Type v)
    [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [Ring.KrullDimLE 1 R] :
    Ring.KrullDimLE 1 (integralClosure R K) := by
  exact krullDimLE_one_of_integral (R := R) (S := integralClosure R K)

end Negativity

namespace Negativity

/-- A finite injective polynomial normalization of a domain of dimension at most
one has at most one polynomial variable, over any base field. -/
theorem noetherNormalization_variable_count_le_one
    {k : Type u} {A : Type v} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Ring.KrullDimLE 1 A]
    {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] A)
    (hg : Function.Injective g) (hfin : g.Finite) : s ≤ 1 := by
  letI := g.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial (Fin s) k) A := hfin
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) A :=
    Algebra.IsIntegral.of_finite (MvPolynomial (Fin s) k) A
  have hdim : Ring.KrullDimLE 1 (MvPolynomial (Fin s) k) :=
    krullDimLE_one_of_integral_injective hg
  rw [Ring.krullDimLE_iff,
    MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field] at hdim
  simpa using hdim

/-- The dimension-one form of Noether normalization over an arbitrary field.
The finite map has zero or one polynomial variables; no separability is used. -/
theorem exists_finite_inj_algHom_of_fg_dimLE_one
    (k : Type u) (A : Type v) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A] :
    ∃ s : ℕ, s ≤ 1 ∧ ∃ g : MvPolynomial (Fin s) k →ₐ[k] A,
      Function.Injective g ∧ g.Finite := by
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  exact ⟨s, noetherNormalization_variable_count_le_one g hg hfin, g, hg, hfin⟩

end Negativity
