import FanoThreefolds.NativeGenusSevenConstructionAdjacentExchange
import FanoThreefolds.NativeGenusSevenConstructionAdjacentMatrix
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Module

namespace FanoThreefolds.PanelE.GenusSeven.Adjacent
variable {R : Type*} [CommRing R]

private def rowValue {M : Type*} [AddCommGroup M] [Module R M]
    (row : Fin 10 → R) (v : Fin 10 → M) : M := ∑ j, row j • v j

private theorem rowValue_entry {M : Type*} [AddCommGroup M] [Module R M]
    (c : Fin 10) (a : R) (v : Fin 10 → M) : rowValue (jacobianEntry c a) v = a • v c := by
  simp [rowValue,jacobianEntry,ite_smul]

private theorem rowValue_add {M : Type*} [AddCommGroup M] [Module R M]
    (a b : Fin 10 → R) (v : Fin 10 → M) : rowValue (a + b) v = rowValue a v + rowValue b v := by
  simp only [rowValue,Pi.add_apply,add_smul,Finset.sum_add_distrib]

/-- The differential of the ten coordinate functions for every derivation
on the reciprocal-pivot locus. -/
theorem derivative {K M : Type*} [CommRing K] [Algebra K R] [AddCommGroup M] [Module K M] [Module R M]
    (D : Derivation K R M) (x : Fin 10 → R) (z : R) (inv : z*x 0=1) (i : Fin 10) :
    D (exchange x z i) = ∑ j, jacobian x z i j • D (x j) := by
  let d := fun j : Fin 10 => D (x j)
  have dz : D z = -(z^2) • D (x 0) := D.leibniz_of_mul_eq_one inv
  have firstRow : D (-z) = rowValue (jacobianEntry 0 (z^2)) d := by
    rw [rowValue_entry,map_neg,dz,neg_smul,neg_neg]
  have scaled (r : Fin 10) : D (z * x r) = rowValue (jacobianScaledRow x z r) d := by
    simp only [jacobianScaledRow,rowValue_add,rowValue_entry,D.leibniz,dz,d,smul_smul] <;> module
  have corrected (r a b c e : Fin 10) :
      D (x r + z * (x a * x b - x c * x e)) = rowValue (jacobianMinorRow x z r a b c e) d := by
    simp only [jacobianMinorRow,rowValue_add,rowValue_entry,one_smul,map_add,map_sub,D.leibniz,
      dz,d,smul_add,smul_sub,smul_smul] <;> module
  change D (exchange x z i) = rowValue (jacobian x z i) d
  fin_cases i
  · exact firstRow
  · exact scaled 1
  · exact scaled 2
  · exact scaled 3
  · exact scaled 4
  · exact scaled 5
  · exact scaled 6
  · exact corrected 7 2 4 1 5
  · exact corrected 8 3 4 1 6
  · exact corrected 9 3 5 2 6

end FanoThreefolds.PanelE.GenusSeven.Adjacent
