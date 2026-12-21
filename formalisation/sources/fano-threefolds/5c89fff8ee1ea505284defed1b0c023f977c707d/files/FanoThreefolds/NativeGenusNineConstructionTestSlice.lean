import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice

variable {R : Type u} [CommRing R]

/-- Coefficient-ring points after setting x=1, Aᵢᵢ=y, Bᵢᵢ=−1 in the symmetric-matrix
chart. The variables a,b,c are its three off-diagonal entries. -/
structure ChartPoint (R : Type u) [CommRing R] where
  y : R
  a : R
  b : R
  c : R
  ha : a ^ 2 = y ^ 2 + 1
  hb : b ^ 2 = y ^ 2 + 1
  hc : c ^ 2 = y ^ 2 + 1
  hprod : a * b * c = y * (y ^ 2 + 2)

/-- Coefficient-ring points of the product of one monic quartic and two monic quadratics. -/
structure Parameters (R : Type u) [CommRing R] where
  y : R
  e : R
  f : R
  quartic : y ^ 4 + y ^ 2 = 1
  e_sq : e ^ 2 = 1
  f_sq : f ^ 2 = 1

theorem chart_quartic (p : ChartPoint R) : p.y ^ 4 + p.y ^ 2 = 1 := by
  have h : (p.y ^ 2 + 1) ^ 3 = (p.y * (p.y ^ 2 + 2)) ^ 2 := calc
    (p.y ^ 2 + 1) ^ 3 = p.a ^ 2 * p.b ^ 2 * p.c ^ 2 := by rw [p.ha, p.hb, p.hc]; ring
    _ = (p.a * p.b * p.c) ^ 2 := by ring
    _ = _ := by rw [p.hprod]
  linear_combination -h

def inverseY (y : R) : R := y * (y ^ 2 + 1)

theorem y_mul_inverse {y : R} (h : y ^ 4 + y ^ 2 = 1) : y * inverseY y = 1 := by
  unfold inverseY
  linear_combination h

theorem inverse_sq {y : R} (h : y ^ 4 + y ^ 2 = 1) : inverseY y ^ 2 = y ^ 2 + 1 := by
  unfold inverseY
  linear_combination (y ^ 2 + 1) * h

theorem inverse_cube {y : R} (h : y ^ 4 + y ^ 2 = 1) : inverseY y ^ 3 = y * (y ^ 2 + 2) := by
  calc
    inverseY y ^ 3 = inverseY y * inverseY y ^ 2 := by ring
    _ = inverseY y * (y ^ 2 + 1) := by rw [inverse_sq h]
    _ = _ := by unfold inverseY; linear_combination y * h

def parameters (p : ChartPoint R) : Parameters R where
  y := p.y
  e := p.y * p.a
  f := p.y * p.b
  quartic := chart_quartic p
  e_sq := by rw [mul_pow, p.ha]; linear_combination chart_quartic p
  f_sq := by rw [mul_pow, p.hb]; linear_combination chart_quartic p

def chart (p : Parameters R) : ChartPoint R where
  y := p.y
  a := p.e * inverseY p.y
  b := p.f * inverseY p.y
  c := p.e * p.f * inverseY p.y
  ha := by rw [mul_pow, p.e_sq, one_mul, inverse_sq p.quartic]
  hb := by rw [mul_pow, p.f_sq, one_mul, inverse_sq p.quartic]
  hc := by rw [mul_pow, mul_pow, p.e_sq, p.f_sq, one_mul, one_mul, inverse_sq p.quartic]
  hprod := by
    calc
      _ = p.e ^ 2 * p.f ^ 2 * inverseY p.y ^ 3 := by ring
      _ = _ := by rw [p.e_sq, p.f_sq, one_mul, one_mul, inverse_cube p.quartic]

theorem sign_product (p : ChartPoint R) :
    (p.y * p.a) * (p.y * p.b) * (p.y * p.c) = 1 := by
  calc
    _ = p.y ^ 3 * (p.a * p.b * p.c) := by ring
    _ = p.y ^ 3 * (p.y * (p.y ^ 2 + 2)) := by rw [p.hprod]
    _ = 1 := by linear_combination (p.y ^ 2 + 1) * chart_quartic p

theorem third_sign (p : ChartPoint R) :
    (p.y * p.a) * (p.y * p.b) = p.y * p.c := by
  have hc : (p.y * p.c) ^ 2 = 1 := by rw [mul_pow, p.hc]; linear_combination chart_quartic p
  calc
    _ = ((p.y * p.a) * (p.y * p.b)) * ((p.y * p.c) ^ 2) := by rw [hc, mul_one]
    _ = ((p.y * p.a) * (p.y * p.b) * (p.y * p.c)) * (p.y * p.c) := by ring
    _ = _ := by rw [sign_product, one_mul]

theorem parameters_chart (p : Parameters R) : parameters (chart p) = p := by
  have cancel (a : R) : p.y * (a * inverseY p.y) = a := by
    calc
      _ = a * (p.y * inverseY p.y) := by ring
      _ = a := by rw [y_mul_inverse p.quartic, mul_one]
  cases p
  simp_all [parameters, chart]

theorem chart_parameters (p : ChartPoint R) : chart (parameters p) = p := by
  have cancel (a : R) : (p.y * a) * inverseY p.y = a := by
    calc
      _ = a * (p.y * inverseY p.y) := by ring
      _ = a := by rw [y_mul_inverse (chart_quartic p), mul_one]
  have third := third_sign p
  cases p
  simp_all [parameters, chart]

/-- Pointwise, over every coefficient algebra, by integral polynomials in both directions. -/
def chartEquiv : ChartPoint R ≃ Parameters R :=
  ⟨parameters, chart, chart_parameters, parameters_chart⟩

end FanoThreefolds.PanelE.GenusNine.TestSlice
