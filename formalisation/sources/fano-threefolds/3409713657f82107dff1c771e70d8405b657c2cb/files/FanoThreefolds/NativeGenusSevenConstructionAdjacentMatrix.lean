import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.VecNotation

namespace FanoThreefolds.PanelE.GenusSeven.Adjacent
variable {R : Type*} [CommRing R]

/-- A row with the indicated coefficient in one column. -/
def jacobianEntry (c : Fin 10) (a : R) (j : Fin 10) : R := if c = j then a else 0

def jacobianScaledRow (x : Fin 10 → R) (z : R) (r : Fin 10) : Fin 10 → R :=
  jacobianEntry 0 (-(z^2 * x r)) + jacobianEntry r z

/-- Row of the derivative of `x r + z * (x i * x j - x l * x m)`
when `z` is the reciprocal of `x 0`. -/
def jacobianMinorRow (x : Fin 10 → R) (z : R) (r i j l m : Fin 10) : Fin 10 → R :=
  jacobianEntry 0 (-(z^2 * (x i * x j - x l * x m))) +
    jacobianEntry i (z * x j) + jacobianEntry j (z * x i) +
    jacobianEntry l (-(z * x m)) + jacobianEntry m (-(z * x l)) + jacobianEntry r 1

/-- The ten rows correspond to the reciprocal pivot, the six rescaled
coordinates and the three corrected coordinates. -/
def jacobian (x : Fin 10 → R) (z : R) : Matrix (Fin 10) (Fin 10) R :=
  ![jacobianEntry 0 (z^2),
    jacobianScaledRow x z 1, jacobianScaledRow x z 2, jacobianScaledRow x z 3,
    jacobianScaledRow x z 4, jacobianScaledRow x z 5, jacobianScaledRow x z 6,
    jacobianMinorRow x z 7 2 4 1 5,
    jacobianMinorRow x z 8 3 4 1 6,
    jacobianMinorRow x z 9 3 5 2 6]

end FanoThreefolds.PanelE.GenusSeven.Adjacent
