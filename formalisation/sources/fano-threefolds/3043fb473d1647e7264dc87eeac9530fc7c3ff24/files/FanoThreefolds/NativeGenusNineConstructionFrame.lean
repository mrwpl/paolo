import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

universe u
namespace FanoThreefolds.PanelE.GenusNine.Frame

open Matrix
variable {R : Type u} [CommRing R]
abbrev Block (R : Type u) := Matrix (Fin 3) (Fin 3) R

/-- The actual three-column minors formed by replacing column i of the first
block by column j of the second block, with the replacement left in position i. -/
noncomputable def mixed (E F : Block R) : Block R := E.adjugate * F

theorem mixed_eq_replaced_minor (E F : Block R) (i j : Fin 3) :
    mixed E F i j = (E.updateCol i (fun a => F a j)).det := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

/-- Polynomial identities, without a nonvanishing pivot-minor hypothesis. -/
theorem adjugate_mixed (E F : Block R) : (mixed E F).adjugate = E.det • mixed F E := by
  unfold mixed
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_adjugate']
  simp [Matrix.mul_smul]

theorem det_mixed (E F : Block R) : (mixed E F).det = E.det ^ 2 * F.det := by
  simp [mixed, Matrix.det_mul, Matrix.det_adjugate]

theorem mixed_mul_swapped (E F : Block R) : mixed E F * mixed F E = (E.det * F.det) • (1 : Block R) := by
  calc
    _ = E.adjugate * (F * F.adjugate) * E := by simp only [mixed, Matrix.mul_assoc]
    _ = (E.det * F.det) • (1 : Block R) := by
      rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm]

/-- The three diagonal entries of the cofactor matrix when the original
matrix is symmetric. They control every remaining off-diagonal at infinity. -/
theorem adjugate_diagonals (M : Block R) (h : M.IsSymm) :
    M.adjugate 0 0 = M 1 1 * M 2 2 - M 1 2 ^ 2 ∧
    M.adjugate 1 1 = M 0 0 * M 2 2 - M 0 2 ^ 2 ∧
    M.adjugate 2 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  have s21 : M 2 1 = M 1 2 := congrFun (congrFun h 1) 2
  have s20 : M 2 0 = M 0 2 := congrFun (congrFun h 0) 2
  have s10 : M 1 0 = M 0 1 := congrFun (congrFun h 0) 1
  rw [Matrix.adjugate_fin_three]
  simp [s21, s20, s10, pow_two]

end FanoThreefolds.PanelE.GenusNine.Frame
