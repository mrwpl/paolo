import FanoThreefolds.NativeGenusSevenConstructionAdjacentMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FanoThreefolds.PanelE.GenusSeven.Adjacent
variable {R : Type*} [CommRing R]

private def rowThrough (r : Fin 10) (u : Fin 10 → R) : Prop := ∀ c, r < c → u c = 0

private theorem first_through (a : R) : rowThrough 0 (jacobianEntry 0 a) := by
  intro c hc
  exact if_neg (ne_of_lt hc)

private theorem scaled_through (x : Fin 10 → R) (z : R) (r : Fin 10) :
    rowThrough r (jacobianScaledRow x z r) := by
  intro c h
  have h0 : (0 : Fin 10) ≠ c := ne_of_lt (lt_of_le_of_lt (Fin.zero_le r) h)
  simp [jacobianScaledRow,jacobianEntry,h0,ne_of_lt h]

private theorem minor_through (x : Fin 10 → R) (z : R) (r i j l m : Fin 10)
    (hi : i ≤ r) (hj : j ≤ r) (hl : l ≤ r) (hm : m ≤ r) :
    rowThrough r (jacobianMinorRow x z r i j l m) := by
  intro c h
  have before {a : Fin 10} (ha : a ≤ r) : a ≠ c := ne_of_lt (lt_of_le_of_lt ha h)
  simp [jacobianMinorRow,jacobianEntry,before (Fin.zero_le r),before hi,before hj,
    before hl,before hm,ne_of_lt h]

theorem jacobian_isLowerTriangular (x : Fin 10 → R) (z : R) : (jacobian x z).IsLowerTriangular := by
  have support (r : Fin 10) : rowThrough r (jacobian x z r) := by
    fin_cases r
    · exact first_through (z^2)
    · exact scaled_through x z 1
    · exact scaled_through x z 2
    · exact scaled_through x z 3
    · exact scaled_through x z 4
    · exact scaled_through x z 5
    · exact scaled_through x z 6
    · exact minor_through x z 7 2 4 1 5 (by decide) (by decide) (by decide) (by decide)
    · exact minor_through x z 8 3 4 1 6 (by decide) (by decide) (by decide) (by decide)
    · exact minor_through x z 9 3 5 2 6 (by decide) (by decide) (by decide) (by decide)
  intro i j hij
  exact support i j hij

private theorem jacobian_diagonal (x : Fin 10 → R) (z : R) :
    (fun i => jacobian x z i i) = ![z^2,z,z,z,z,z,z,1,1,1] := by
  funext i
  fin_cases i <;> norm_num [jacobian,jacobianScaledRow,jacobianMinorRow,jacobianEntry]

theorem determinant (x : Fin 10 → R) (z : R) : (jacobian x z).det = z^8 := by
  calc
    _ = ∏ i, jacobian x z i i :=
      Matrix.det_of_isLowerTriangular _ (jacobian_isLowerTriangular x z)
    _ = ∏ i : Fin 10, (![z^2,z,z,z,z,z,z,1,1,1] : Fin 10 → R) i :=
      Finset.prod_congr rfl (fun i _ => congrFun (jacobian_diagonal x z) i)
    _ = z^8 := by simp [Fin.prod_univ_succ] <;> ring

end FanoThreefolds.PanelE.GenusSeven.Adjacent
