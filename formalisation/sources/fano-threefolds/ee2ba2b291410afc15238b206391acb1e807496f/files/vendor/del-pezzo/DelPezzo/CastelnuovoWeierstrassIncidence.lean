import StacksFrontier.RingTheory.MvPowerSeries.InverseFunction
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open AlgebraicGeometry CategoryTheory
open Stacks.MvPowerSeries.RegularParameters

universe u v

namespace DelPezzo.WeierstrassIncidence

variable {R : Type u} [CommRing R]

/-- The coefficients of the quartic and sextic in the binary identity
`g = p² - q³ - f q`. The input lists the five coefficients of `f`, the three
of `q`, and the four of `p`, in increasing powers of the second variable. -/
def coefficients (x : Fin 12 → R) : Fin 12 → R :=
  ![x 0, x 1, x 2, x 3, x 4,
    x 8 ^ 2 - x 5 ^ 3 - x 0 * x 5,
    2 * x 8 * x 9 - 3 * x 5 ^ 2 * x 6 - (x 0 * x 6 + x 1 * x 5),
    2 * x 8 * x 10 + x 9 ^ 2 - (3 * x 5 ^ 2 * x 7 + 3 * x 5 * x 6 ^ 2)
      - (x 0 * x 7 + x 1 * x 6 + x 2 * x 5),
    2 * x 8 * x 11 + 2 * x 9 * x 10 - (6 * x 5 * x 6 * x 7 + x 6 ^ 3)
      - (x 1 * x 7 + x 2 * x 6 + x 3 * x 5),
    2 * x 9 * x 11 + x 10 ^ 2 - (3 * x 5 * x 7 ^ 2 + 3 * x 6 ^ 2 * x 7)
      - (x 2 * x 7 + x 3 * x 6 + x 4 * x 5),
    2 * x 10 * x 11 - 3 * x 6 * x 7 ^ 2 - (x 3 * x 7 + x 4 * x 6),
    x 11 ^ 2 - x 7 ^ 3 - x 4 * x 7]

def quartic (x : Fin 12 → R) (s t : R) : R :=
  x 0 * s^4 + x 1 * s^3*t + x 2 * s^2*t^2 + x 3 * s*t^3 + x 4 * t^4

def quadratic (x : Fin 12 → R) (s t : R) : R :=
  x 5 * s^2 + x 6 * s*t + x 7 * t^2

def cubic (x : Fin 12 → R) (s t : R) : R :=
  x 8 * s^3 + x 9 * s^2*t + x 10 * s*t^2 + x 11 * t^3

def sextic (x : Fin 12 → R) (s t : R) : R :=
  x 5 * s^6 + x 6 * s^5*t + x 7 * s^4*t^2 + x 8 * s^3*t^3 +
    x 9 * s^2*t^4 + x 10 * s*t^5 + x 11 * t^6

/-- The coefficient morphism preserves the quartic and implements the actual
binary sextic identity over every commutative ring. -/
theorem binaryForms_coefficients (x : Fin 12 → R) (s t : R) :
    quartic (coefficients x) s t = quartic x s t ∧
    sextic (coefficients x) s t =
      (cubic x s t)^2 - (quadratic x s t)^3 - quartic x s t * quadratic x s t := by
  constructor
  · rfl
  · simp [sextic, cubic, quadratic, quartic, coefficients]
    ring

private theorem map_coefficients {S : Type v} [CommRing S] (φ : R →+* S)
    (x : Fin 12 → R) (i : Fin 12) :
    φ (coefficients x i) = coefficients (fun j => φ (x j)) i := by
  fin_cases i <;> simp [coefficients, map_ofNat]

/-- The chosen source point is `(f,q,p) = (s⁴,0,t³)`. Its target has
`(f,g) = (s⁴,t⁶)`, with the same coefficient vector in the target coordinates. -/
def basePoint (R : Type u) [CommRing R] : Fin 12 → R :=
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private theorem map_basePoint {S : Type v} [CommRing S] (φ : R →+* S) (i : Fin 12) :
    φ (basePoint R i) = basePoint S i := by
  fin_cases i <;> simp [basePoint]

private def centered (x : Fin 12 → R) (i : Fin 12) : R :=
  coefficients (fun j => x j + basePoint R j) i - basePoint R i

/-- The diagonal entries of the linear part at the chosen coefficient vector, in
the order quartic, quadratic, cubic for the source. -/
def tangentDiagonal (R : Type u) [CommRing R] : Fin 12 → R :=
  ![1, 1, 1, 1, 1, -1, -1, -1, 2, 2, 2, 2]

variable (k : Type u) [Field k]

private abbrev Series (k : Type u) := MvPowerSeries (Fin 12) k
private abbrev Polynomials (k : Type u) [CommSemiring k] := MvPolynomial (Fin 12) k

private theorem centered_constantCoeff (i : Fin 12) :
    MvPowerSeries.constantCoeff (centered (MvPowerSeries.X : Fin 12 → Series k) i) = 0 := by
  fin_cases i <;> simp [centered, coefficients, basePoint]

/-- The twelve translated universal output polynomials, expanded at the chosen source point. -/
noncomputable def centeredParameters (i : Fin 12) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin 12) k) :=
  ⟨centered MvPowerSeries.X i, by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      centered_constantCoeff]
    exact not_isUnit_zero⟩

/-- The Jacobian of the actual coefficient polynomials at the chosen point.
On a tangent binary sextic the last seven coordinates are `-s⁴ δq + 2 t³ δp`. -/
theorem coefficient_jacobian :
    jacobian (centeredParameters k) = Matrix.diagonal (tangentDiagonal k) := by
  classical
  ext i j
  change MvPowerSeries.coeff (Finsupp.single j 1) (centered MvPowerSeries.X i) =
    Matrix.diagonal (tangentDiagonal k) i j
  fin_cases i <;>
    simp [centered, coefficients, basePoint, tangentDiagonal, Matrix.diagonal_apply,
      pow_succ, coeff_single_one_mul, MvPowerSeries.coeff_index_single_X,
      MvPowerSeries.coeff_one, eq_comm, mul_ite, neg_ite, map_ofNat] <;>
    split_ifs <;> ring

private theorem centered_aeval_injective [CharZero k] :
    Function.Injective (MvPolynomial.aeval (R := k)
      (centered (MvPowerSeries.X : Fin 12 → Series k))) := by
  classical
  have hz (i) : MvPowerSeries.constantCoeff (centeredParameters k i : Series k) = 0 :=
    centered_constantCoeff k i
  have hdet : IsUnit (jacobian (centeredParameters k)).det := by
    rw [coefficient_jacobian, Matrix.det_diagonal, isUnit_iff_ne_zero]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    fin_cases i <;> norm_num [tangentDiagonal]
  obtain ⟨b, hb, hinv⟩ := exists_right_inverse_of_jacobian_isUnit (centeredParameters k) hz hdet
  have hi := injective_subst_of_right_inverse (centeredParameters k) hz b hb hinv
  intro F G h
  apply MvPolynomial.coe_injective (Fin 12) k
  apply hi
  simpa only [MvPowerSeries.subst_coe, centeredParameters] using h

/-- The coordinate ring homomorphism of the incidence map
`(f,q,p) ↦ (f,p² - q³ - f q)` on the two affine coefficient spaces. -/
noncomputable def coordinateMap : MvPolynomial (Fin 12) k →ₐ[k] MvPolynomial (Fin 12) k :=
  MvPolynomial.aeval (coefficients MvPolynomial.X)

private noncomputable def translate (a : Fin 12 → k) : Polynomials k →ₐ[k] Polynomials k :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i))

private theorem translate_injective (a : Fin 12 → k) : Function.Injective (translate k a) := by
  have h : (translate k (-a)).comp (translate k a) = AlgHom.id k (Polynomials k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translate, AlgHom.comp_apply, MvPolynomial.algebraMap_eq]
  intro F G heq
  have := congrArg (translate k (-a)) heq
  change ((translate k (-a)).comp (translate k a)) F =
    ((translate k (-a)).comp (translate k a)) G at this
  simpa only [h, AlgHom.id_apply] using this

/-- The twelve universal coefficients are algebraically independent in characteristic
zero. The proof uses the formal inverse function theorem at the displayed point. -/
theorem coordinateMap_injective [CharZero k] : Function.Injective (coordinateMap k) := by
  let x : Fin 12 → Series k := MvPowerSeries.X
  let v := MvPolynomial.aeval (R := k) (fun i => x i + basePoint (Series k) i)
  let w := MvPolynomial.aeval (R := k) (centered x)
  have h : v.comp (coordinateMap k) = w.comp (translate k (basePoint k)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change v (MvPolynomial.aeval (coefficients MvPolynomial.X) (MvPolynomial.X i)) =
      w (MvPolynomial.aeval _ (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    calc
      v (coefficients MvPolynomial.X i) = coefficients (fun j => v (MvPolynomial.X j)) i :=
        map_coefficients v.toRingHom _ i
      _ = w (MvPolynomial.X i + MvPolynomial.C (basePoint k i)) := by
        simp only [v, w, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C, centered,
          map_basePoint (algebraMap k (Series k)), sub_add_cancel]
  intro F G hFG
  apply translate_injective k (basePoint k)
  apply centered_aeval_injective k
  change (w.comp (translate k (basePoint k))) F = (w.comp (translate k (basePoint k))) G
  rw [← h]
  exact congrArg v hFG

/-- The morphism between the actual affine schemes of coefficients is dominant. -/
theorem isDominant_coefficientMorphism [CharZero k] :
    IsDominant (Spec.map (CommRingCat.ofHom (coordinateMap k).toRingHom)) := by
  constructor
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (coordinateMap k).toRingHom).mpr
  rw [(RingHom.injective_iff_ker_eq_bot (coordinateMap k).toRingHom).mp (coordinateMap_injective k)]
  exact bot_le

end DelPezzo.WeierstrassIncidence
