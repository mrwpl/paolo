import RationalCurves.WeightedCharacters
import Mathlib.AlgebraicGeometry.Scheme

/-!
# The overlap calculation on a scheme

Version 13, lines 58–76, 85–94. We work in local frames on a Zariski
cover. On any open contained in an overlap, changes of frame have entries
in the actual ring of regular functions on that open. The polynomial
transitions commute with restriction. In these frames the determinant
and the indicated power of the dual line have identical gluing functions.

This file uses the cocycle presentation of bundles. Identifying these
presentations with the sheaf constructions used later is a separate step.
-/

open AlgebraicGeometry CategoryTheory Matrix
open scoped Classical
universe u v

namespace RationalCurves
noncomputable section

/-- A trivializing open cover, without any choice of affine embedding. -/
structure Charts (X : Scheme.{u}) (J : Type v) where
  domain : J → X.Opens
  covers : ∀ x : X, ∃ i, x ∈ domain i

variable {X : Scheme.{u}} {J : Type v} {U : Charts X J}

def restriction {A B : X.Opens} (h : B ≤ A) : Γ(X, A) →+* Γ(X, B) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- Matrices take coordinates in chart j to coordinates in chart i.
The cocycle is specified on all subopens of triple overlaps. -/
structure Frames (U : Charts X J) (I : Type) [Fintype I] [DecidableEq I] where
  change : ∀ (i j : J) (V : X.Opens), V ≤ U.domain i → V ≤ U.domain j → GL I Γ(X, V)
  restrict : ∀ i j A B hi hj (h : B ≤ A),
    GeneralLinearGroup.map (restriction (X := X) h) (change i j A hi hj) =
      change i j B (h.trans hi) (h.trans hj)
  refl : ∀ i A hi, change i i A hi hi = 1
  comp : ∀ i j l A hi hj hl, change i j A hi hj * change j l A hj hl = change i l A hi hl

/-- Line bundle gluing functions, with multiplication in the units of O_X. -/
@[ext] structure LineFrames (U : Charts X J) where
  change : ∀ (i j : J) (V : X.Opens), V ≤ U.domain i → V ≤ U.domain j → Γ(X, V)ˣ
  restrict : ∀ i j A B hi hj (h : B ≤ A),
    Units.map (restriction (X := X) h) (change i j A hi hj) = change i j B (h.trans hi) (h.trans hj)
  refl : ∀ i A hi, change i i A hi hi = 1
  comp : ∀ i j l A hi hj hl, change i j A hi hj * change j l A hj hl = change i l A hi hl

/-- The determinant line in the wedge of the ordered frame. -/
def Frames.det {I : Type} [Fintype I] [DecidableEq I] (T : Frames U I) : LineFrames U where
  change i j V hi hj := (T.change i j V hi hj).det
  restrict i j A B hi hj h := by
    rw [← GeneralLinearGroup.map_det, T.restrict]
  refl i A hi := by rw [T.refl, map_one]
  comp i j l A hi hj hl := by rw [← map_mul, T.comp]

/-- Integral tensor powers of a line, with negative powers using the dual. -/
def LineFrames.power (L : LineFrames U) (n : ℤ) : LineFrames U where
  change i j V hi hj := L.change i j V hi hj ^ n
  restrict i j A B hi hj h := by rw [map_zpow, L.restrict]
  refl i A hi := by rw [L.refl, one_zpow]
  comp i j l A hi hj hl := by rw [← mul_zpow, L.comp]

namespace Weights
variable {k r : ℕ} [NeZero k] (W : Weights k)

/-- Weight-m polynomial functions on k copies of the original bundle. -/
def polynomialFrames (m : ℕ) (T : Frames U (Fin r)) : Frames U (W.Mon r m) where
  change i j V hi hj := W.frameMatrix m r _ (T.change i j V hi hj)
  restrict i j A B hi hj h := by
    rw [← T.restrict i j A B hi hj h]
    exact W.frameMatrix_map m _ _
  refl i A hi := by rw [T.refl, map_one]
  comp i j l A hi hj hl := by rw [← map_mul, T.comp]

/-- In the local monomial frames the entire determinant cocycle is
the negative integral power of the determinant cocycle of T. -/
theorem polynomialFrames_det [NeZero r] (m : ℕ) (T : Frames U (Fin r)) :
    (W.polynomialFrames m T).det = T.det.power (-(W.exponent r m : ℤ)) := by
  apply LineFrames.ext
  funext i j V hi hj
  exact W.frameMatrix_det m (T.change i j V hi hj)

end Weights
end
end RationalCurves
