import RationalCurves.WeightedDiagonal
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Determinant of weighted polynomial substitution

Version 13, lines 85–94. We prove the character calculation, rather than
assuming a classification of algebraic characters. On a diagonal the
column exponents are equal. On a transvection a conjugation argument
forces the character to be one. We can perform this calculation on the
generic matrix over a characteristic-zero fraction field, then specialize
the polynomial identity over the integers to **every** coefficient ring.
In particular no characteristic assumption is needed on the variety.
-/

open Matrix MvPolynomial

namespace RationalCurves.Weights
noncomputable section

variable {k r : ℕ} [NeZero k] (W : Weights k)
variable {R S : Type*} [CommRing R] [CommRing S]

/-- The polynomial character is compatible with arbitrary ring maps. -/
theorem character_map (m : ℕ) (f : R →+* S) (A : Matrix (Fin r) (Fin r) R) :
    f (W.character m r R A) = W.character m r S (f.mapMatrix A) := by
  classical
  change f (LinearMap.det (W.pull m A)) = LinearMap.det (W.pull m (f.mapMatrix A))
  rw [← LinearMap.det_toMatrix (W.monomialBasis R r m), f.map_det,
    ← LinearMap.det_toMatrix (W.monomialBasis S r m)]
  congr 1
  ext M N
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, W.repr_coeff, W.repr_coeff, W.pull_basis, W.pull_basis,
    ← MvPolynomial.coeff_map]
  simp only [linearForm, map_prod, map_pow, map_sum, map_mul, MvPolynomial.map_X,
    MvPolynomial.map_C, RingHom.mapMatrix_apply, Matrix.map_apply]

variable [NeZero r]

/-- Conjugating an elementary shear by a diagonal doubling one row
squares the shear. A multiplicative character is therefore trivial on it. -/
theorem character_shear {K : Type*} [Field K] [CharZero K] (m : ℕ)
    (i j : Fin r) (hij : i ≠ j) (a : K) :
    W.character m r K (transvection i j a) = 1 := by
  let χ := W.character m r K
  let d : Fin r → K := fun s => if i = s then 2 else 1
  have hd : χ (diagonal d) ≠ 0 := by
    rw [show χ = W.character m r K from rfl, W.character_diagonal, Matrix.det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun s _ => by
      unfold d; split <;> simp)
  have ht : χ (transvection i j a) ≠ 0 := by
    apply left_ne_zero_of_mul (b := χ (transvection i j (-a)))
    rw [← map_mul, transvection_mul_transvection_same _ _ hij, add_neg_cancel,
      transvection_zero, map_one]
    exact one_ne_zero
  have h : diagonal d * transvection i j a =
      (transvection i j a * transvection i j a) * diagonal d := by
    rw [transvection_mul_transvection_same _ _ hij]
    unfold transvection
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    ext s t
    rw [diagonal_mul, mul_diagonal, Matrix.single_apply, Matrix.single_apply]
    by_cases he : i = s ∧ j = t
    · rcases he with ⟨rfl, rfl⟩
      simp [d, hij, two_mul]
    · simp [he]
  have he := congrArg χ h
  rw [map_mul, map_mul, map_mul, mul_comm (χ (diagonal d))] at he
  have hh := mul_right_cancel₀ hd he
  exact mul_left_cancel₀ ht (hh.symm.trans (mul_one _).symm)

theorem character_field {K : Type*} [Field K] [CharZero K] (m : ℕ)
    (A : Matrix (Fin r) (Fin r) K) :
    W.character m r K A = A.det ^ W.exponent r m := by
  apply Matrix.diagonal_transvection_induction _ A
  · exact fun d _ => W.character_diagonal m d
  · intro t
    rw [t.det, one_pow]
    exact W.character_shear m t.i t.j t.hij t.c
  · intro B D hB hD
    rw [map_mul, hB, hD, Matrix.det_mul, mul_pow]

/-- The universal identity descends to the integer polynomial ring,
and hence to rings of local sections in either characteristic. -/
theorem character_eq (m : ℕ) (A : Matrix (Fin r) (Fin r) R) :
    W.character m r R A = A.det ^ W.exponent r m := by
  let P := MvPolynomial (Fin r × Fin r) ℤ
  let U : Matrix (Fin r) (Fin r) P := Matrix.of fun i j => X (i,j)
  let F := FractionRing P
  let ι := algebraMap P F
  have hi : Function.Injective ι := IsFractionRing.injective P F
  have : CharZero F := by
    constructor
    intro a b hab
    apply Nat.cast_injective (R := P)
    apply hi
    simpa only [map_natCast] using hab
  have hu : W.character m r P U = U.det ^ W.exponent r m := by
    apply hi
    rw [W.character_map, map_pow, RingHom.map_det, W.character_field]
  let ev : P →+* R := eval₂Hom (Int.castRingHom R) (fun x => A x.1 x.2)
  have hev : ev.mapMatrix U = A := by
    ext i j
    exact eval₂Hom_X' _ _ (i,j)
  have h := congrArg ev hu
  rw [W.character_map, map_pow, RingHom.map_det, hev] at h
  exact h

end
end RationalCurves.Weights
