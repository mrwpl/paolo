import FanoThreefolds.APIGenusEightConstructionUnit01
import FanoThreefolds.PanelBPluckerFrame

open AlgebraicGeometry
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame

noncomputable def nativeCoordEquiv : Sum (Fin 15) (Fin 15) ≃ Fin (Grassmannian.pluckerDim 4 6 + 1) :=
  signedColumnEquiv.trans (Grassmannian.pluckerIndexEquiv 4 6)

theorem thirty : Grassmannian.pluckerDim 4 6 = 29 := by
  have h := Fintype.card_congr nativeCoordEquiv
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

section
variable {R : Type*} [CommRing R]

def minor (M : Matrix (Fin 2) (Fin 6) R) (a b : Fin 6) : R := M 0 a * M 1 b - M 0 b * M 1 a
def matrixMinors (M : Matrix (Fin 2) (Fin 6) R) (i : Fin 15) := Grassmannian.plucker M (plus i)

theorem minor_plus (M : Matrix (Fin 2) (Fin 6) R) (i : Fin 15) :
    matrixMinors M i = minor M (pairs i).1.1 (pairs i).1.2 := Matrix.det_fin_two _

theorem minus_minor (M : Matrix (Fin 2) (Fin 6) R) (i : Fin 15) :
    Grassmannian.plucker M (minus i) = -matrixMinors M i := by
  rw [minor_plus]
  change Matrix.det _ = _
  rw [Matrix.det_fin_two]
  change minor M (pairs i).1.2 (pairs i).1.1 = _
  simp only [minor, neg_sub]
end

namespace SampleRows
/-- Two integral matrices test all the ambient charts and all the charts of
    the Schubert boundary respectively. Do the finite arithmetic over ℤ,
    before interpreting their minors in the ground field. -/
private def heights (b : Bool) : Fin 6 → ℤ :=
  if b then ![0,0,1,2,3,4] else ![0,1,2,3,4,5]
private def delta (b : Bool) (t : Fin 15) : ℤ :=
  heights b (pairs t).val.2 - heights b (pairs t).val.1

def matrix (k : Type u) [Field k] (b : Bool) : Matrix (Fin 2) (Fin 6) k :=
  ![fun _ => 1, fun j => (heights b j : k)]

private theorem det_eq (k : Type u) [Field k] (b : Bool) (t : Fin 15) :
    matrixMinors (matrix k b) t = (delta b t : k) := by
  rw [minor_plus]; change 1 * (heights b (pairs t).val.2 : k) -
    1 * (heights b (pairs t).val.1 : k) = ((heights b (pairs t).val.2 - heights b (pairs t).val.1 : ℤ) : k)
  rw [Int.cast_sub,one_mul,one_mul]

theorem first (k : Type u) [Field k] : matrixMinors (matrix k false) 0 = 1 :=
  (det_eq k false 0).trans (Int.cast_one (R := k))
theorem second (k : Type u) [Field k] : matrixMinors (matrix k true) 1 = 1 :=
  (det_eq k true 1).trans (Int.cast_one (R := k))
theorem missing (k : Type u) [Field k] : matrixMinors (matrix k true) 0 = 0 :=
  (det_eq k true 0).trans (Int.cast_zero (R := k))

theorem ambient_ne (k : Type u) [Field k] [CharZero k] (t : Fin 15) :
    matrixMinors (matrix k false) t ≠ 0 := by
  rw [det_eq, Int.cast_ne_zero]; exact (by decide : ∀ i, delta false i ≠ 0) t

theorem boundary_ne (k : Type u) [Field k] [CharZero k] (t : Fin 15) (ht : t ≠ 0) :
    matrixMinors (matrix k true) t ≠ 0 := by
  rw [det_eq, Int.cast_ne_zero]; exact (by decide : ∀ i, i ≠ 0 → delta true i ≠ 0) t ht

end SampleRows
end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
