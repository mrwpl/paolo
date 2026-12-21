import FanoThreefolds.NativeGenusTenConstructionChartVectors
import Mathlib.Algebra.MvPolynomial.Eval

open MvPolynomial
namespace FanoThreefolds.PanelE.GenusTen.Adjacent
open FanoThreefolds.PanelE.GenusTen.Adjoint
variable {R : Type*} [CommRing R]

/-- Reorder (e,f,i,j,h) as (j,i,f,h,e), reversing h in the second frame. -/
def orient (b : Bool) (x : Fin 5 → R) : Fin 5 → R :=
  ![x 3, x 2, x 1, if b then -x 4 else x 4, x 0]

def unorient (b : Bool) (x : Fin 5 → R) : Fin 5 → R :=
  ![x 4, x 2, x 1, x 0, if b then -x 3 else x 3]

theorem orient_map {T : Type*} [CommRing T] (φ : R →+* T) (b : Bool) (x : Fin 5 → R) :
    φ ∘ orient b x = orient b (φ ∘ x) := by
  funext i
  cases b <;> fin_cases i <;> simp [orient]

noncomputable def orientation (K : Type*) [CommRing K] (b : Bool) :
    MvPolynomial (Fin 5) K ≃ₐ[K] MvPolynomial (Fin 5) K :=
  AlgEquiv.ofAlgHom (aeval (orient b (X (R := K)))) (aeval (unorient b (X (R := K))))
    (by apply MvPolynomial.algHom_ext; intro i; cases b <;> fin_cases i <;> simp [orient, unorient])
    (by apply MvPolynomial.algHom_ext; intro i; cases b <;> fin_cases i <;> simp [orient, unorient])

theorem orientation_X (K : Type*) [CommRing K] (b : Bool) (i : Fin 5) :
    orientation K b (X i) = orient b (X (R := K)) i := aeval_X _ _

/-- Triangular coordinate change from p₁₅ to p₁₆. Here z times j is one. -/
def exchange (x : Fin 5 → R) (z : R) : Fin 5 → R :=
  ![z, z * x 1, z * (x 1 * x 1) - x 2, z * x 3,
    x 3 + x 4 * x 0 - x 2 * x 1 - x 1 * x 2 + z * (x 1 * x 1 * x 1)]

private theorem scaled_f (f i j z : R) (inv : z * j = 1) :
    z * (i ^ 2 - f * j) = z * (i * i) - f := by
  calc
    _ = z * (i * i) - (z * j) * f := by ring
    _ = _ := by rw [inv, one_mul]

private theorem scaled_e (e f i j h z : R) (inv : z * j = 1) :
    -(z * ((-h - e * j + f * i) * j - (i ^ 2 - f * j) * i)) =
      h + e * j - f * i - i * f + z * (i * i * i) := by
  calc
    _ = (z * j) * (h + e * j - f * i - i * f) + z * (i * i * i) := by ring
    _ = _ := by rw [inv, one_mul]

private theorem read_one (p : Fin 14 → R) :
    chartParameters 1 p = ![-p 3, p 8, -p 9, p 0, -p 12] := rfl

theorem orient_scaled_graph (x : Fin 5 → R) (z : R) (inv : z * x 3 = 1) :
    orient true (chartParameters 1 (fun i => z * graph x i)) = exchange (orient false x) z := by
  rw [read_one]
  funext i
  fin_cases i
  · exact mul_one z
  · change -(z * -x 2) = z * x 2
    rw [mul_neg, neg_neg]
  · exact scaled_f (x 1) (x 2) (x 3) z inv
  · exact neg_neg (z * x 4)
  · exact scaled_e (x 0) (x 1) (x 2) (x 3) (x 4) z inv

end FanoThreefolds.PanelE.GenusTen.Adjacent
