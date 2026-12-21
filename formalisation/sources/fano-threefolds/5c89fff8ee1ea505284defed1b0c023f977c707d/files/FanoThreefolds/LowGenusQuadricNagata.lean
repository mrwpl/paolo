import FanoThreefolds.LowGenusQuadricAway
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open Polynomial

namespace FanoThreefolds.PanelE.QuadricFactorial

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [IsNoetherianRing R]

/-- The complement of the elimination chart is a prime divisor when `a` is prime
and `b` remains prime on `a=0`. Nagata's criterion applies to the literal quotient. -/
theorem linearRelation_factorial {a b : R} (ha : Prime a)
    (hb : Prime (Ideal.Quotient.mk (Ideal.span {a}) b)) :
    IsDomain (AdjoinRoot (linearRelation a b)) ∧
    UniqueFactorizationMonoid (AdjoinRoot (linearRelation a b)) := by
  let F := linearRelation a b
  let J : Ideal R := Ideal.span {a}
  let m := Ideal.Quotient.mk J
  have ma : m a = 0 := Ideal.Quotient.mk_singleton_self a
  have mb : Prime (m b) := hb
  have coprime : IsRelPrime a b := ha.irreducible.isRelPrime_iff_not_dvd.mpr fun h =>
    mb.ne_zero ((Ideal.Quotient.eq_zero_iff_dvd a b).mpr h)
  have fp : Prime F := (irreducible_C_mul_X_add_C ha.ne_zero coprime).prime
  letI domF : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime fp
  refine ⟨domF, ?_⟩
  have red : F.map m = C (m b) := by simp [F, linearRelation, ma]
  have cprime : Prime (C (m b)) := Polynomial.prime_C_iff.mpr mb
  let J' : Ideal (R ⧸ J)[X] := Ideal.span {F.map m}
  letI domRed : IsDomain ((R ⧸ J)[X] ⧸ J') := by
    apply (Ideal.Quotient.isDomain_iff_prime J').mpr
    change (Ideal.span {F.map m} : Ideal (R ⧸ J)[X]).IsPrime
    rw [red]
    exact (Ideal.span_singleton_prime cprime.ne_zero).mpr cprime
  let B := AdjoinRoot F
  let p : R →+* B := AdjoinRoot.of F
  have domClosed : IsDomain (B ⧸ J.map p) := MulEquiv.isDomain ((R ⧸ J)[X] ⧸ J')
    (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot J F).toMulEquiv
  have closedPrime : (Ideal.span {p a} : Ideal B).IsPrime := by
    have hp := (Ideal.Quotient.isDomain_iff_prime (J.map p)).mp domClosed
    simpa only [J, Ideal.map_span, Set.image_singleton] using hp
  have deg : F.degree ≠ 0 := by
    change degree (C a * X + C b) ≠ 0
    rw [degree_linear ha.ne_zero]
    exact one_ne_zero
  have pa : p a ≠ 0 := fun h => ha.ne_zero
    (AdjoinRoot.of.injective_of_degree_ne_zero deg (h.trans p.map_zero.symm))
  have paPrime : Prime (p a) := (Ideal.span_singleton_prime pa).mp closedPrime
  apply (UniqueFactorizationMonoid.iff_localizationAway_of_prime paPrime).mpr
  exact (linearRelationAwayEquiv a b).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

/-- If `q` is a prime polynomial in the remaining variables, `uv+q` has a
factorial coordinate ring, including when the underlying quadric is singular. -/
theorem hyperbolicPair_factorial (q : R) (hq : Prime q) :
    IsDomain (AdjoinRoot (linearRelation (X : R[X]) (C q))) ∧
    UniqueFactorizationMonoid (AdjoinRoot (linearRelation (X : R[X]) (C q))) := by
  apply linearRelation_factorial Polynomial.prime_X
  have reduction : Prime (Ideal.Quotient.mk
      (Ideal.span ({(X : R[X]) - C (0 : R)} : Set R[X])) (C q)) := by
    let e := Polynomial.quotientSpanXSubCAlgEquiv (0 : R)
    apply (MulEquiv.prime_iff e).mp
    simpa only [e, Polynomial.quotientSpanXSubCAlgEquiv_mk, eval_C] using hq
  have generator : (X : R[X]) - C (0 : R) = X := by rw [map_zero,sub_zero]
  exact (congrArg (fun a : R[X] => Prime (Ideal.Quotient.mk (Ideal.span {a}) (C q))) generator).mp reduction

end FanoThreefolds.PanelE.QuadricFactorial
