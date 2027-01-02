import RationalCurves.WeightedDeterminants
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# The inverse-substitution representation

Version 13, lines 85–94. The coefficient-ring naturality makes the matrix
calculation applicable on every overlap of a vector-bundle trivialization.
-/

open Matrix MvPolynomial
open scoped Classical

namespace RationalCurves.Weights
noncomputable section

variable {k r : ℕ} [NeZero k] (W : Weights k)
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Precomposition by g⁻¹, simultaneously in all k blocks. -/
def frameAction (m : ℕ) (r : ℕ) (R : Type*) [CommRing R] :
    GL (Fin r) R →* Module.End R (W.space R r m) where
  toFun g := W.pull m (g⁻¹).val
  map_one' := by rw [inv_one, Units.val_one, W.pull_one]
  map_mul' g h := by rw [_root_.mul_inv_rev, Units.val_mul, W.pull_mul]; rfl

theorem frameAction_apply (m : ℕ) (g : GL (Fin r) R) (p : W.space R r m) :
    (W.frameAction m r R g p).val =
    aeval (fun x : Index k r => ∑ j, C ((g⁻¹).val x.2 j) * X (x.1,j)) p.val := rfl

/-- The actual transition matrix in the ordered family of monomials. -/
def frameMatrix (m : ℕ) (r : ℕ) (R : Type*) [CommRing R] :
    GL (Fin r) R →* GL (W.Mon r m) R :=
  ((LinearMap.toMatrixAlgEquiv (W.monomialBasis R r m)).toAlgHom.toMonoidHom.comp
    (W.frameAction m r R)).toHomUnits

theorem frameMatrix_val (m : ℕ) (g : GL (Fin r) R) :
    (W.frameMatrix m r R g).val = LinearMap.toMatrix (W.monomialBasis R r m)
      (W.monomialBasis R r m) (W.pull m (g⁻¹).val) := rfl

theorem frameMatrix_entry (m : ℕ) (g : GL (Fin r) R) (M N : W.Mon r m) :
    (W.frameMatrix m r R g).val M N =
      coeff (W.multi M) (∏ x : Index k r, linearForm (g⁻¹).val x ^ N.exp x) := by
  rw [W.frameMatrix_val, LinearMap.toMatrix_apply, W.repr_coeff, W.pull_basis]

/-- Restriction of the frame matrix commutes with change of scalars. -/
theorem frameMatrix_map (m : ℕ) (f : R →+* S) (g : GL (Fin r) R) :
    Units.map f.mapMatrix.toMonoidHom (W.frameMatrix m r R g) =
      W.frameMatrix m r S (Units.map f.mapMatrix.toMonoidHom g) := by
  apply Units.ext
  ext M N
  change f ((W.frameMatrix m r R g).val M N) = _
  rw [W.frameMatrix_entry, W.frameMatrix_entry, ← MvPolynomial.coeff_map, ← map_inv]
  simp only [linearForm, map_prod, map_pow, map_sum, map_mul, MvPolynomial.map_X,
    MvPolynomial.map_C]
  rfl

variable [NeZero r]

theorem frame_determinant (m : ℕ) (g : GL (Fin r) R) :
    LinearMap.det (W.frameAction m r R g) =
      ((g.det⁻¹ : Rˣ).val) ^ W.exponent r m :=
  W.character_eq m (g⁻¹).val

/-- The character of the actual monomial transition is the negative
integral power of the original transition determinant. -/
theorem frameMatrix_det (m : ℕ) (g : GL (Fin r) R) :
    (W.frameMatrix m r R g).det = g.det ^ (-(W.exponent r m : ℤ)) := by
  apply Units.ext
  change (W.frameMatrix m r R g).val.det = _
  rw [frameMatrix_val, LinearMap.det_toMatrix, zpow_neg, zpow_natCast, ← inv_pow]
  exact W.frame_determinant m g

/-- Comparing the two scalar characters recovers the formula over ℕ.
It suffices to evaluate the universal identity at 2 over ℤ. -/
theorem exponent_from_scalars (r m : ℕ) [NeZero r] :
    r * W.exponent r m = ∑ M : W.Mon r m, W.degree M := by
  apply (pow_right_strictMono₀ (show (1 : ℤ) < 2 by decide)).injective
  change (2 : ℤ) ^ (r * W.exponent r m) = (2 : ℤ) ^ ∑ M : W.Mon r m, W.degree M
  rw [pow_mul, W.scalar_comparison, Finset.prod_pow_eq_pow_sum]

end
end RationalCurves.Weights
