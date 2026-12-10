import FanoThreefolds.PanelEPointFiniteBase
import MMP.AlgebraicGeometry.Divisor.LinearSystem
import MMP.AlgebraicGeometry.Divisor.DivisorialSheafTensor

open AlgebraicGeometry CategoryTheory MMP.Mori
open Stacks.SheafOfModules (schemeTensor)

universe u
namespace FanoThreefolds.PanelE

/-- Clear half of the coefficient of the average by one positive denominator. -/
theorem residualMixed_denominator (c : ℚ) (positive : 0 < c) (bound : c ≤ 3/2) :
    ∃ m b : ℕ, 0 < m ∧ b < m ∧ (m : ℚ) * (c / 2) = b := by
  let q := c / 2
  have small : q < 1 := by dsimp [q]; linarith
  have nonnegative : 0 ≤ q := by dsimp [q]; linarith
  have den : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have ratio : (q.den : ℚ) * q = (q.num.toNat : ℚ) := by
    rw [Rat.den_mul_eq_num]
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr nonnegative)).symm
  refine ⟨q.den, q.num.toNat, q.den_pos, ?_, ratio⟩
  have lt : (q.num.toNat : ℚ) < (q.den : ℚ) := by
    rw [← ratio]
    simpa only [mul_one] using mul_lt_mul_of_pos_left small den
  exact_mod_cast lt

variable {W : Scheme.{u}} [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]

/-- This is the integral Weil representative of the actual two-member adjoint boundary. -/
noncomputable abbrev residualMixedWeil (K D₁ D₂ : Divisor W) (m b : ℕ) : Divisor W :=
  m • K + b • (D₁ + D₂)

theorem residualMixed_weil_equalities (D K D₁ D₂ : Divisor W) (m b : ℕ) (c : ℚ)
    (ratio : (m : ℚ) * (c / 2) = b) :
    let E := residualMixedWeil K D₁ D₂ m b
    let boundary := (c / 2) • Divisor.toQDivisor (D₁ + D₂)
    Divisor.toQDivisor E = (m : ℚ) • (Divisor.toQDivisor K + boundary) ∧
      Divisor.toQDivisor (m • D - E) = (m : ℚ) • (Divisor.toQDivisor D -
        (Divisor.toQDivisor K + boundary)) := by
  intro E boundary
  have toQmul (j : ℕ) (V : Divisor W) :
      Divisor.toQDivisor (j • V) = (j : ℚ) • Divisor.toQDivisor V := by
    rw [map_nsmul, Nat.cast_smul_eq_nsmul]
  have numerator : Divisor.toQDivisor E = (m : ℚ) • (Divisor.toQDivisor K + boundary) := by
    dsimp only [E, residualMixedWeil, boundary]
    rw [map_add, toQmul, toQmul, smul_add, smul_smul, ratio]
  exact ⟨numerator, by rw [map_sub, toQmul, numerator, smul_sub]⟩

/-- On a locally factorial ambient scheme the Picard class of the divisorial sheaf acts
additively on ordinary Weil representatives, including principal summands of a member. -/
noncomputable def residualMixedWeilPicard (cart : ∀ D : Divisor W, D.IsCartier) :
    Divisor W →+ W.picardGroup := by
  letI (D : Divisor W) : Stacks.Ample.IsInvertibleModule W D.divisorialSheaf :=
    (cart D).isInvertibleModule_divisorialSheaf
  refine AddMonoidHom.mk' (fun D => pointLineClass D.divisorialSheaf) ?_
  intro D T
  have e : (D+T).divisorialSheaf ≅ schemeTensor W D.divisorialSheaf T.divisorialSheaf :=
    ((cart D).divisorialSheafTensorIso (cart T)).symm
  exact ((W.picardClass_eq_iff _ _ _ _).2 ⟨e⟩).trans
    (Stacks.SheafOfModules.picardClass_schemeTensor W _ _ _ _)

variable [IsIntegral W]

theorem residualMixed_zeroDivisor_class (cart : ∀ D : Divisor W, D.IsCartier)
    (D : Divisor W) (s : D.divisorialSubmodule ⊤) (hs : s ≠ 0) :
    residualMixedWeilPicard cart (D.zeroDivisor s hs) = residualMixedWeilPicard cart D := by
  have eqv : (D.zeroDivisor s hs).LinearlyEquivalent D := by
    refine ⟨(Divisor.isUnit_sectionToRationalFunctions hs).unit, ?_⟩
    rw [D.zeroDivisor_eq s hs, add_sub_cancel_right]
  letI (V : Divisor W) : Stacks.Ample.IsInvertibleModule W V.divisorialSheaf :=
    (cart V).isInvertibleModule_divisorialSheaf
  change pointLineClass (D.zeroDivisor s hs).divisorialSheaf = pointLineClass D.divisorialSheaf
  exact (W.picardClass_eq_iff _ _ _ _).2 ⟨eqv.divisorialSheafIso⟩

/-- The sections keep their actual zero divisors in E. Only this Picard computation uses
their linear equivalence, after the preceding literal equality of rational Weil divisors. -/
theorem residualMixed_members_class (cart : ∀ D : Divisor W, D.IsCartier)
    (K D : Divisor W) (s t : D.divisorialSubmodule ⊤) (hs : s ≠ 0) (ht : t ≠ 0)
    (m b : ℕ) :
    residualMixedWeilPicard cart (residualMixedWeil K (D.zeroDivisor s hs) (D.zeroDivisor t ht) m b) =
      m • residualMixedWeilPicard cart K + b • (residualMixedWeilPicard cart D + residualMixedWeilPicard cart D) := by
  dsimp only [residualMixedWeil]
  rw [map_add, map_nsmul, map_nsmul, map_add, residualMixed_zeroDivisor_class cart D s hs,
    residualMixed_zeroDivisor_class cart D t ht]

end FanoThreefolds.PanelE
