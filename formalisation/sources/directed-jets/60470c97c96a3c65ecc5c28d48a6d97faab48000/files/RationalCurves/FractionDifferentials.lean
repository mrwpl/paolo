import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp

/-! The standard coordinate derivations on the rational function field.
These compare projective chart expressions at the generic point without
choosing rational closed points or making any separability assumption. -/

open MvPolynomial
open scoped nonZeroDivisors
namespace RationalCurves.Projective
noncomputable section

section
variable {K A F : Type*} [Field K] [CommRing A] [IsDomain A] [Field F]
  [Algebra K A] [Algebra K F] [Algebra A F] [IsScalarTower K A F] [IsFractionRing A F]

def fractionLinear (d : Derivation K A A) : Ω[F⁄K] →ₗ[F] F :=
  have : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) A⁰
  (KaehlerDifferential.isBaseChange_of_formallyEtale K A F).lift
    ((Algebra.linearMap A F).comp d.liftKaehlerDifferential)

def fractionDerivative (d : Derivation K A A) : Derivation K F F :=
  (fractionLinear d).compDer (KaehlerDifferential.D K F)

omit [IsDomain A] in
theorem fractionDerivative_on_ring (d : Derivation K A A) (x : A) :
    fractionDerivative d (algebraMap A F x) = algebraMap A F (d x) := by
  change fractionLinear d (KaehlerDifferential.D K F (algebraMap A F x)) = _
  rw [← KaehlerDifferential.map_D K K A F]
  unfold fractionLinear
  rw [IsBaseChange.lift_eq, LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D]
  rfl
end

section
variable {I K F : Type*} [Field K] [Field F] [Algebra K F]
  [Algebra (MvPolynomial I K) F] [IsScalarTower K (MvPolynomial I K) F]
  [IsFractionRing (MvPolynomial I K) F]

def partialAt (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F]
    [Algebra (MvPolynomial I K) F] [IsScalarTower K (MvPolynomial I K) F]
    [IsFractionRing (MvPolynomial I K) F] (a : I) : Derivation K F F :=
  fractionDerivative (pderiv a : Derivation K (MvPolynomial I K) (MvPolynomial I K))

theorem partial_X [DecidableEq I] (a b : I) :
    partialAt K F a (algebraMap (MvPolynomial I K) F (X b)) = if b = a then 1 else 0 := by
  unfold partialAt
  rw [fractionDerivative_on_ring]
  split
  · subst b
    rw [pderiv_X_self, map_one]
  · rw [pderiv_X_of_ne (by assumption), map_zero]

end

section
variable {I K F : Type*} [Fintype I] [Field K] [Field F] [Algebra K F]

/-- Local expression of the Euler injection. On the i-th chart the
coefficients are normalized by the Euler relation. Evaluating the form
on the ambient a-th partial derivative recovers the a-th coefficient. -/
theorem normalized_partial [DecidableEq I] (d : Derivation K F F)
    (z b : I → F) (i a : I) (hi : z i ≠ 0)
    (hd : ∀ l, d (z l) = if l = a then 1 else 0)
    (hb : ∑ l, b l * (z l / z i) = 0) :
    z i * (∑ l, b l * d (z l / z i)) = b a := by
  have h (l : I) : z i * (b l * d (z l / z i)) =
      b l * d (z l) - b l * (z l / z i) * d (z i) := by
    have he := d.leibniz (z i) (z l / z i)
    rw [mul_div_cancel₀ _ hi, smul_eq_mul, smul_eq_mul] at he
    rw [he]
    ring
  rw [Finset.mul_sum]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hb, zero_mul, sub_zero]
  simp [hd]

end
end
end RationalCurves.Projective
