import DelPezzo.QuadricCoordinates
import Mathlib.Tactic.FinCases

open CategoryTheory AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.QuadricMarkedCoordinates

noncomputable section

variable (k : Type u) [CommRing k]

/-- On the first two charts the exceptional directions have coordinates t and s, respectively.
The remaining charts are the product charts (0,1), (1,0), and (1,1). -/
def xTuple : Fin 5 → Fin 2 → MvPolynomial (Fin 2) k :=
  ![![1, X 0], ![1, X 1 * X 0], ![1, X 0], ![X 0, 1], ![X 0, 1]]

def yTuple : Fin 5 → Fin 2 → MvPolynomial (Fin 2) k :=
  ![![1, X 0 * X 1], ![1, X 1], ![X 1, 1], ![1, X 1], ![X 1, 1]]

def planeTuple : Fin 5 → Fin 3 → MvPolynomial (Fin 2) k :=
  ![![X 1, 1, X 0 * X 1], ![1, X 0, X 1 * X 0], ![1, X 0 * X 1, X 0],
    ![X 0 * X 1, 1, X 1], ![X 0, X 1, 1]]

def xPivot : Fin 5 → Fin 2 := ![0, 0, 0, 1, 1]
def yPivot : Fin 5 → Fin 2 := ![0, 0, 1, 0, 1]
def planePivot : Fin 5 → Fin 3 := ![1, 0, 0, 1, 2]

@[simp] theorem xTuple_pivot (i : Fin 5) : xTuple k i (xPivot i) = 1 := by fin_cases i <;> rfl
@[simp] theorem yTuple_pivot (i : Fin 5) : yTuple k i (yPivot i) = 1 := by fin_cases i <;> rfl
@[simp] theorem planeTuple_pivot (i : Fin 5) : planeTuple k i (planePivot i) = 1 := by
  fin_cases i <;> rfl

/-- The two projection maps and the plane map on each marked chart, over the coefficient ring. -/
def xMap (i : Fin 5) : Spec (.of (MvPolynomial (Fin 2) k)) ⟶ AlgebraicGeometry.Proj (polyGrading k 1) :=
  QuadricCoordinates.point k (xTuple k i) (xPivot i) (by simp)

def yMap (i : Fin 5) : Spec (.of (MvPolynomial (Fin 2) k)) ⟶ AlgebraicGeometry.Proj (polyGrading k 1) :=
  QuadricCoordinates.point k (yTuple k i) (yPivot i) (by simp)

def planeMap (i : Fin 5) : Spec (.of (MvPolynomial (Fin 2) k)) ⟶ AlgebraicGeometry.Proj (polyGrading k 2) :=
  QuadricCoordinates.point k (planeTuple k i) (planePivot i) (by simp)

end

end DelPezzo.QuadricMarkedCoordinates
