import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Tactic.Ring
import StacksFrontier.RingTheory.CompleteIntersection.RingMap.Criteria

open Polynomial

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
noncomputable section

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K]
    {L : Type w} [Field L] [Algebra K L]

/-- A negative-degree transition cannot relate two regular polynomial
coefficients on the two affine charts of a projective line. -/
theorem polynomial_obstruction (T : L) (tr : Transcendental K T) (p q : K[X])
    (transition : aeval T⁻¹ q = -T * aeval T p) : p = 0 := by
  have nz := tr.ne_zero
  letI : Invertible T⁻¹ := invertibleOfNonzero (inv_ne_zero nz)
  have reverse := eval₂_reverse_mul_pow (algebraMap K L) T⁻¹ q
  rw [invOf_eq_inv,inv_inv,inv_pow] at reverse
  change aeval T q.reverse * (T ^ q.natDegree)⁻¹ = aeval T⁻¹ q at reverse
  have eq : q.reverse = -(X ^ (q.natDegree + 1) * p) := by
    apply (transcendental_iff_injective.mp tr)
    rw [map_neg,map_mul,map_pow,aeval_X,pow_succ]
    rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ nz),transition] at reverse
    rw [reverse]
    ring
  by_contra h
  have lt := reverse_natDegree_le q
  rw [eq,natDegree_neg,natDegree_mul (pow_ne_zero _ X_ne_zero) h,natDegree_X_pow] at lt
  omega

/-- Derivative holding the coefficients fixed. -/
def vertical (k : Type u) [Field k] [Algebra k K] : Derivation k K[X] K[X] :=
  derivative'.restrictScalars k

/-- Derivative holding the indeterminate fixed. -/
def horizontal (D : Derivation k K K) : Derivation k K[X] K[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

@[simp] theorem vertical_X : vertical k (X : K[X]) = 1 := by
  change derivative (X : K[X]) = 1
  exact derivative_X

@[simp] theorem vertical_C (a : K) : vertical k (C a) = 0 := by
  change derivative (C a) = 0
  exact derivative_C

@[simp] theorem horizontal_X (D : Derivation k K K) : horizontal D X = 0 := by
  change PolynomialModule.equivPolynomialSelf (D.mapCoeffs X) = 0
  rw [Derivation.mapCoeffs_X,map_zero]

@[simp] theorem horizontal_C (D : Derivation k K K) (a : K) :
    horizontal D (C a) = C (D a) := by
  change PolynomialModule.equivPolynomialSelf (D.mapCoeffs (C a)) = C (D a)
  rw [Derivation.mapCoeffs_C]
  rw [PolynomialModule.equivPolynomialSelf_apply_eq,PolynomialModule.equivPolynomial_single,
    monomial_zero_left]

variable [Algebra k L] [IsScalarTower k K L]

/-- Chain rule for coefficient and parameter derivatives, with values
in the common field of the two affine charts. -/
theorem line_chain_rule (D : Derivation k K K) (δ : Derivation k L L)
    (extend : ∀ a, δ (algebraMap K L a) = algebraMap K L (D a)) (z : L) (p : K[X]) :
    δ (aeval z p) = aeval z (horizontal D p) + δ z * aeval z (vertical k p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul,aeval_C,aeval_X,map_pow,Derivation.leibniz,
      Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,extend,horizontal_C,
      vertical_C,horizontal_X,vertical_X,map_add,map_zero,map_one,map_natCast]
    ring

theorem horizontal_at (D : Derivation k K K) (a : K) (da : D a = 0) (p : K[X]) :
    aeval a (horizontal D p) = D (aeval a p) := by
  have h := line_chain_rule D D (fun _ => rfl) a p
  rw [da,zero_mul,add_zero] at h
  exact h.symm

/-- Extending a derivation of the parameter ring to its rational function field. -/
theorem extend_to_fraction (D : Derivation k K[X] K[X]) :
    ∃ E : Derivation k (FractionRing K[X]) (FractionRing K[X]), ∀ p : K[X],
      E (algebraMap K[X] (FractionRing K[X]) p) =
        algebraMap K[X] (FractionRing K[X]) (D p) := by
  letI : Algebra.FormallyEtale K[X] (FractionRing K[X]) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors K[X])
  exact RingHom.exists_derivation_of_formallyEtale
    (B := FractionRing K[X]) ((Algebra.linearMap K[X] (FractionRing K[X])).compDer D)

/-- Evaluating in the fraction field at the image of X is the natural inclusion. -/
theorem aeval_fraction (p : K[X]) :
    aeval (algebraMap K[X] (FractionRing K[X]) X) p =
      algebraMap K[X] (FractionRing K[X]) p := by
  let h := IsScalarTower.toAlgHom K K[X] (FractionRing K[X])
  have e : aeval (h X) = h.comp (aeval X) := aeval_algHom h X
  rw [aeval_X_left] at e
  exact DFunLike.congr_fun e p

theorem transcendental_fraction (K : Type v) [Field K] :
    Transcendental K (algebraMap K[X] (FractionRing K[X]) X) := by
  rw [transcendental_iff_injective]
  intro p q h
  rw [aeval_fraction,aeval_fraction] at h
  exact IsFractionRing.injective K[X] (FractionRing K[X]) h

@[simp] theorem horizontal_zero (p : K[X]) : horizontal (0 : Derivation k K K) p = 0 := by
  ext i
  rw [coeff_zero]
  rfl

/-- The horizontal derivatives on a line have no transition factor. -/
theorem horizontal_change (T : L) (D : Derivation k K K) (δ : Derivation k L L)
    (extend : ∀ a, δ (algebraMap K L a) = algebraMap K L (D a)) (fixed : δ T = 0)
    (p : K[X]) : δ (aeval T⁻¹ p) = aeval T⁻¹ (horizontal D p) := by
  rw [line_chain_rule D δ extend,δ.leibniz_inv,fixed,smul_zero,zero_mul,add_zero]

/-- The vertical derivative transforms by the inverse-square Jacobian. -/
theorem vertical_change (T : L) (δ : Derivation k L L)
    (extend : ∀ a, δ (algebraMap K L a) = 0) (unit : δ T = 1) (p : K[X]) :
    δ (aeval T⁻¹ p) = -(T⁻¹ ^ 2) * aeval T⁻¹ (vertical k p) := by
  have eq (a : K) : δ (algebraMap K L a) = algebraMap K L ((0 : Derivation k K K) a) := by
    rw [extend,Derivation.zero_apply,map_zero]
  rw [line_chain_rule 0 δ eq,horizontal_zero,map_zero,zero_add,δ.leibniz_inv,
    smul_eq_mul,unit,mul_one]

end
end FanoThreefolds.PanelE.GenusBound.GenericLine
