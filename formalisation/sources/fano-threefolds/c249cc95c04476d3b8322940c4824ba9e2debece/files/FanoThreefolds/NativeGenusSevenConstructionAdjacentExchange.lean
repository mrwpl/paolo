import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

open MvPolynomial
namespace FanoThreefolds.PanelE.GenusSeven.Adjacent
variable {R : Type*} [CommRing R]

/-- The adapted order and signs of the adjacent ten affine coordinates. -/
def orient (x : Fin 10 → R) : Fin 10 → R :=
  ![x 0,x 4,x 5,x 6,-x 1,-x 2,-x 3,x 7,x 8,x 9]
def unorient (x : Fin 10 → R) : Fin 10 → R :=
  ![x 0,-x 4,-x 5,-x 6,x 1,x 2,x 3,x 7,x 8,x 9]

theorem orient_map {T : Type*} [CommRing T] (φ : R →+* T) (x : Fin 10 → R) :
    φ ∘ orient x = orient (φ ∘ x) := by funext i; fin_cases i <;> simp [orient]

noncomputable def orientation (K : Type*) [CommRing K] :
    MvPolynomial (Fin 10) K ≃ₐ[K] MvPolynomial (Fin 10) K :=
  AlgEquiv.ofAlgHom (aeval (orient (X (R := K)))) (aeval (unorient (X (R := K))))
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [orient,unorient])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [orient,unorient])

theorem orientation_X (K : Type*) [CommRing K] (j : Fin 10) :
    orientation K (X j) = orient (X (R := K)) j := aeval_X _ _

def exchange (x : Fin 10 → R) (z : R) : Fin 10 → R :=
  ![-z,z*x 1,z*x 2,z*x 3,z*x 4,z*x 5,z*x 6,
    x 7 + z*(x 2*x 4-x 1*x 5), x 8 + z*(x 3*x 4-x 1*x 6),
    x 9 + z*(x 3*x 5-x 2*x 6)]

end FanoThreefolds.PanelE.GenusSeven.Adjacent
