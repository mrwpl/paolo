import StacksFrontier.RingTheory.MvPowerSeries.InverseFunction
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open AlgebraicGeometry CategoryTheory Stacks.MvPowerSeries.RegularParameters

universe u v

namespace DelPezzo.LowDegreeIncidence

variable {R : Type u} [CommRing R]

/-- A polynomial endomorphism whose formal expansion at zero has invertible linear
part induces an injection on coordinate rings. This formulation takes the expanded
coordinates as elements of the power-series maximal ideal. -/
theorem coordinateRing_injective_of_linearPart {k : Type u} [Field k] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) k)
    (p : Fin n → IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) k))
    (hp : ∀ i, MvPolynomial.aeval (R := k) (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) k)
      (f i) = (p i : MvPowerSeries (Fin n) k)) (hd : IsUnit (jacobian p).det) :
    Function.Injective (MvPolynomial.aeval (R := k) f) := by
  let ev := MvPolynomial.aeval (R := k) (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) k)
  let a := MvPolynomial.aeval (R := k) (fun i => (p i : MvPowerSeries (Fin n) k))
  have he : ev.comp (MvPolynomial.aeval f) = a := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [a, AlgHom.comp_apply, MvPolynomial.aeval_X] using hp i
  have hz (i) := constantCoeff_eq_zero_of_mem_maximalIdeal (p i).property
  obtain ⟨b, hb, hi⟩ := exists_right_inverse_of_jacobian_isUnit p hz hd
  have inj := injective_subst_of_right_inverse p hz b hb hi
  intro F G h
  apply MvPolynomial.coe_injective (Fin n) k
  apply inj
  have hv := congrArg ev h
  change (ev.comp (MvPolynomial.aeval f)) F = (ev.comp (MvPolynomial.aeval f)) G at hv
  rw [he] at hv
  simpa only [MvPowerSeries.subst_coe] using hv

private theorem dominant_of_injective {k : Type u} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (hi : Function.Injective f) :
    IsDominant (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
  constructor
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f.toRingHom).mpr
  rw [(RingHom.injective_iff_ker_eq_bot f.toRingHom).mp hi]
  exact bot_le

namespace Quartic

/-- The normal-coordinate terms of a general homogeneous quartic in three variables.
The constant translation fixes a member at which the incidence is transverse. -/
def normalTerms (x : Fin 15 → R) (s t z : R) : R :=
  s^3 * z + x 0 * s^3 * z + x 1 * s^2 * t * z +
    x 2 * s * t^2 * z + x 3 * t^3 * z + x 4 * s^2 * z^2 +
    x 5 * s * t * z^2 + x 6 * t^2 * z^2 + x 7 * s * z^3 +
    x 8 * t * z^3 + x 9 * z^4

/-- The homogeneous equation in the parameterized coefficient space. -/
def form (x : Fin 15 → R) (s t z : R) : R :=
  normalTerms x s t z + t^4 + x 10 * s^4 + x 11 * s^3 * t +
    x 12 * s^2 * t^2 + x 13 * s * t^3 + x 14 * t^4

def lineZ (x : Fin 15 → R) (s t : R) : R := x 10 * s + x 11 * t

def squareRoot (x : Fin 15 → R) (s t : R) : R := t^2 + x 12*s^2 + x 13*s*t + x 14*t^2

/-- The nonbinary coefficients stay free. Substitution of the line gives the
remaining binary coefficients explicitly in ascending powers of t. -/
def coefficients (x : Fin 15 → R) : Fin 15 → R :=
  ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9,
    x 12^2 - (x 0 * x 10 + x 4 * x 10^2 + x 7 * x 10^3 +
      x 9 * x 10^4 + x 10),
    2*x 12*x 13 - (x 0 * x 11 + x 1 * x 10 + 2 * x 4 * x 10 * x 11 +
      x 5 * x 10^2 + 3 * x 7 * x 10^2 * x 11 + x 8 * x 10^3 +
      4 * x 9 * x 10^3 * x 11 + x 11),
    x 13^2 + 2*x 12*(1+x 14) - (x 1 * x 11 + x 2 * x 10 + x 4 * x 11^2 +
      2 * x 5 * x 10 * x 11 + x 6 * x 10^2 + 3 * x 7 * x 10 * x 11^2 +
      3 * x 8 * x 10^2 * x 11 + 6 * x 9 * x 10^2 * x 11^2),
    2*x 13*(1+x 14) - (x 2 * x 11 + x 3 * x 10 + x 5 * x 11^2 +
      2 * x 6 * x 10 * x 11 + x 7 * x 11^3 + 3 * x 8 * x 10 * x 11^2 +
      4 * x 9 * x 10 * x 11^3),
    2*x 14 + x 14^2 - (x 3 * x 11 + x 6 * x 11^2 + x 8 * x 11^3 +
      x 9 * x 11^4)]

/-- Every marked parameter gives a genuine polynomial identity on its line. -/
theorem restrict_to_line (x : Fin 15 → R) (s t : R) :
    form (coefficients x) s t (lineZ x s t) = (squareRoot x s t)^2 := by
  simp [form, normalTerms, coefficients, lineZ, squareRoot]
  ring

variable (k : Type u) [Field k]

private abbrev Series (k : Type u) := MvPowerSeries (Fin 15) k

private noncomputable def parameters (i : Fin 15) : IsLocalRing.maximalIdeal (Series k) :=
  ⟨coefficients MvPowerSeries.X i, by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    have h : MvPowerSeries.constantCoeff (coefficients (MvPowerSeries.X : Fin 15 → Series k) i) = 0 := by
      fin_cases i <;> simp [coefficients]
    rw [h]
    exact not_isUnit_zero⟩

private def diagonal : Fin 15 → k := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 2, 2, 2]

/-- The marked-parameter morphism between actual affine coefficient schemes. -/
noncomputable def coordinateMap : MvPolynomial (Fin 15) k →ₐ[k] MvPolynomial (Fin 15) k :=
  MvPolynomial.aeval (coefficients MvPolynomial.X)

/-- Quartics whose restriction to a marked line is a square dominate the coefficient space. -/
theorem isDominant_coefficientMorphism [CharZero k] :
    IsDominant (Spec.map (CommRingCat.ofHom (coordinateMap k).toRingHom)) := by
  classical
  apply dominant_of_injective
  apply coordinateRing_injective_of_linearPart _ (parameters k)
  · intro i
    fin_cases i <;> simp [parameters, coefficients]
  · have h : jacobian (parameters k) = Matrix.diagonal (diagonal k) := by
      ext i j
      change MvPowerSeries.coeff (Finsupp.single j 1) (coefficients MvPowerSeries.X i) =
        Matrix.diagonal (diagonal k) i j
      fin_cases i <;>
        simp [coefficients, diagonal, Matrix.diagonal_apply, pow_succ, coeff_single_one_mul,
          MvPowerSeries.coeff_index_single_X, MvPowerSeries.coeff_one, eq_comm, mul_ite,
          neg_ite, map_ofNat]
    rw [h, Matrix.det_diagonal, isUnit_iff_ne_zero]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    fin_cases i <;> norm_num [diagonal]

end Quartic

namespace Cubic

/-- The normal-coordinate terms of a general homogeneous cubic in four variables.
The constant translation fixes a member at which the incidence is transverse. -/
def normalTerms (x : Fin 20 → R) (s t z w : R) : R :=
  s^2 * z + t^2 * w + x 0 * s^2 * z +
    x 1 * s * t * z + x 2 * t^2 * z + x 3 * s^2 * w +
    x 4 * s * t * w + x 5 * t^2 * w + x 6 * s * z^2 +
    x 7 * t * z^2 + x 8 * s * z * w + x 9 * t * z * w +
    x 10 * s * w^2 + x 11 * t * w^2 + x 12 * z^3 +
    x 13 * z^2 * w + x 14 * z * w^2 + x 15 * w^3

/-- The homogeneous equation in the parameterized coefficient space. -/
def form (x : Fin 20 → R) (s t z w : R) : R :=
  normalTerms x s t z w + x 16 * s^3 + x 17 * s^2 * t + x 18 * s * t^2 +
    x 19 * t^3

def lineZ (x : Fin 20 → R) (s t : R) : R := x 16 * s + x 17 * t

def lineW (x : Fin 20 → R) (s t : R) : R := x 18 * s + x 19 * t

/-- The nonbinary coefficients stay free. Substitution of the line gives the
remaining binary coefficients explicitly in ascending powers of t. -/
def coefficients (x : Fin 20 → R) : Fin 20 → R :=
  ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 14, x 15,
    0 - (x 0 * x 16 + x 3 * x 18 + x 6 * x 16^2 +
      x 8 * x 16 * x 18 + x 10 * x 18^2 + x 12 * x 16^3 +
      x 13 * x 16^2 * x 18 + x 14 * x 16 * x 18^2 + x 15 * x 18^3 +
      x 16),
    0 - (x 0 * x 17 + x 1 * x 16 + x 3 * x 19 +
      x 4 * x 18 + 2 * x 6 * x 16 * x 17 + x 7 * x 16^2 +
      x 8 * x 16 * x 19 + x 8 * x 17 * x 18 + x 9 * x 16 * x 18 +
      2 * x 10 * x 18 * x 19 + x 11 * x 18^2 + 3 * x 12 * x 16^2 * x 17 +
      x 13 * x 16^2 * x 19 + 2 * x 13 * x 16 * x 17 * x 18 + 2 * x 14 * x 16 * x 18 * x 19 +
      x 14 * x 17 * x 18^2 + 3 * x 15 * x 18^2 * x 19 + x 17),
    0 - (x 1 * x 17 + x 2 * x 16 + x 4 * x 19 +
      x 5 * x 18 + x 6 * x 17^2 + 2 * x 7 * x 16 * x 17 +
      x 8 * x 17 * x 19 + x 9 * x 16 * x 19 + x 9 * x 17 * x 18 +
      x 10 * x 19^2 + 2 * x 11 * x 18 * x 19 + 3 * x 12 * x 16 * x 17^2 +
      2 * x 13 * x 16 * x 17 * x 19 + x 13 * x 17^2 * x 18 + x 14 * x 16 * x 19^2 +
      2 * x 14 * x 17 * x 18 * x 19 + 3 * x 15 * x 18 * x 19^2 + x 18),
    0 - (x 2 * x 17 + x 5 * x 19 + x 7 * x 17^2 +
      x 9 * x 17 * x 19 + x 11 * x 19^2 + x 12 * x 17^3 +
      x 13 * x 17^2 * x 19 + x 14 * x 17 * x 19^2 + x 15 * x 19^3 +
      x 19)]

/-- Every marked parameter gives a genuine polynomial identity on its line. -/
theorem restrict_to_line (x : Fin 20 → R) (s t : R) :
    form (coefficients x) s t (lineZ x s t) (lineW x s t) = 0 := by
  simp [form, normalTerms, coefficients, lineZ, lineW]
  ring

variable (k : Type u) [Field k]

private abbrev Series (k : Type u) := MvPowerSeries (Fin 20) k

private noncomputable def parameters (i : Fin 20) : IsLocalRing.maximalIdeal (Series k) :=
  ⟨coefficients MvPowerSeries.X i, by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    have h : MvPowerSeries.constantCoeff (coefficients (MvPowerSeries.X : Fin 20 → Series k) i) = 0 := by
      fin_cases i <;> simp [coefficients]
    rw [h]
    exact not_isUnit_zero⟩

private def diagonal : Fin 20 → k := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1]

/-- The marked-parameter morphism between actual affine coefficient schemes. -/
noncomputable def coordinateMap : MvPolynomial (Fin 20) k →ₐ[k] MvPolynomial (Fin 20) k :=
  MvPolynomial.aeval (coefficients MvPolynomial.X)

set_option maxHeartbeats 1200000 in
/-- Cubics containing a marked line dominate the space of cubic equations. -/
theorem isDominant_coefficientMorphism [CharZero k] :
    IsDominant (Spec.map (CommRingCat.ofHom (coordinateMap k).toRingHom)) := by
  classical
  apply dominant_of_injective
  apply coordinateRing_injective_of_linearPart _ (parameters k)
  · intro i
    fin_cases i <;> simp [parameters, coefficients]
  · have h : jacobian (parameters k) = Matrix.diagonal (diagonal k) := by
      ext i j
      change MvPowerSeries.coeff (Finsupp.single j 1) (coefficients MvPowerSeries.X i) =
        Matrix.diagonal (diagonal k) i j
      fin_cases i <;>
        simp [coefficients, diagonal, Matrix.diagonal_apply, pow_succ, coeff_single_one_mul,
          MvPowerSeries.coeff_index_single_X, MvPowerSeries.coeff_one, eq_comm, mul_ite,
          neg_ite, map_ofNat]
    rw [h, Matrix.det_diagonal, isUnit_iff_ne_zero]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    fin_cases i <;> norm_num [diagonal]

end Cubic

end DelPezzo.LowDegreeIncidence
