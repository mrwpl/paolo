import Mathlib.Algebra.MvPolynomial.PDeriv
import RationalCurves.WeightDetection

/-! Extract the first variation at the origin of a polynomial chart.
This works in arbitrary characteristic. -/

open MvPolynomial
namespace RationalCurves.Jets
noncomputable section

variable {σ D : Type*} [CommRing D] (i : σ)

def linearAt (i : σ) : MvPolynomial σ D →ₗ[D] D :=
  lcoeff D (Finsupp.single i 1)

theorem linearAt_eq (p : MvPolynomial σ D) :
    linearAt i p = coeff (Finsupp.single i 1) p := rfl

theorem pderiv_value (p : MvPolynomial σ D) :
    linearAt i p = constantCoeff (pderiv i p) := by
  simp [linearAt_eq,constantCoeff_eq,coeff_pderiv]

theorem linearAt_mul (p q : MvPolynomial σ D) :
    linearAt i (p*q) = constantCoeff p * linearAt i q + constantCoeff q * linearAt i p := by
  simp only [pderiv_value]
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]

theorem linearAt_C (a : D) : linearAt i (C a) = 0 := by
  rw [pderiv_value]
  simp

theorem linearAt_X [DecidableEq σ] (j : σ) :
    linearAt i (X j : MvPolynomial σ D) = if i = j then 1 else 0 := by
  classical
  by_cases h : i = j
  · subst j
    rw [linearAt_eq,coeff_X_same,if_pos rfl]
  · rw [pderiv_value]
    simp [h,pderiv_X_of_ne (Ne.symm h)]

theorem linearAt_weight {w : σ → ℕ} {m : ℕ} {p : MvPolynomial σ D}
    (hp : p.IsWeightedHomogeneous w m) (h : w i ≠ m) : linearAt i p = 0 := by
  rw [linearAt_eq]
  by_contra hn
  apply h
  simpa [Finsupp.weight_single] using hp hn

theorem const_weight {w : σ → ℕ} {m : ℕ} {p : MvPolynomial σ D}
    (hp : p.IsWeightedHomogeneous w m) (h : 0 ≠ m) : constantCoeff p = 0 := by
  rw [constantCoeff_eq]
  by_contra hn
  apply h
  simpa using hp hn

end
end RationalCurves.Jets
