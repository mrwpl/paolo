import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

namespace FanoThreefolds.PanelE.GenusNine.Adjacent

variable {R : Type*} [CommRing R]

/-- Principal pivot transform of a symmetric three-by-three matrix. Coordinates
are in upper triangular order and the new complementary first column has sign minus. -/
def exchange (x : Fin 6 → R) (z : R) : Fin 6 → R :=
  ![-z, z*x 1, z*x 2, x 3-z*x 1*x 1, x 4-z*x 1*x 2, x 5-z*x 2*x 2]

def jacobian (x : Fin 6 → R) (z : R) : Matrix (Fin 6) (Fin 6) R :=
  ![![z^2,0,0,0,0,0],
    ![-z^2*x 1,z,0,0,0,0],
    ![-z^2*x 2,0,z,0,0,0],
    ![z^2*x 1*x 1,-2*z*x 1,0,1,0,0],
    ![z^2*x 1*x 2,-z*x 2,-z*x 1,0,1,0],
    ![z^2*x 2*x 2,0,-2*z*x 2,0,0,1]]

theorem derivative {k M : Type*} [CommRing k] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] (D : Derivation k R M)
    (x : Fin 6 → R) (z : R) (inv : z*x 0 = 1) (i : Fin 6) :
    D (exchange x z i) = ∑ j, jacobian x z i j • D (x j) := by
  have dz := D.leibniz_of_mul_eq_one inv
  fin_cases i <;> simp [exchange, jacobian, Fin.sum_univ_succ, D.leibniz, dz,
    smul_add, smul_neg, smul_smul] <;> module

theorem determinant (x : Fin 6 → R) (z : R) : (jacobian x z).det = z^4 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_succ, jacobian]; ring
  · intro i j lt
    change i.val < j.val at lt
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd lt (by decide)

end FanoThreefolds.PanelE.GenusNine.Adjacent
