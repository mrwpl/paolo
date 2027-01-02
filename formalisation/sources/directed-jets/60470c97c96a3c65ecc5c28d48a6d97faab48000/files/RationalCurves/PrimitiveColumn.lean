import RationalCurves.LinearSeparation
import Mathlib.LinearAlgebra.Basis.Basic

/-! Detecting a primitive column modulo every ideal. This is used
for the vertical column of a local adapted frame. -/

open Module
namespace RationalCurves
noncomputable section
variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] {r d : ℕ}

theorem primitive_column (b : Basis (Fin r) R E) (e : Basis (Fin (d+1)) R E) (z : R)
    (h : ∀ j, b.repr (e 0) j ∈ Ideal.span {z}) : IsUnit z := by
  let L := Ideal.span ({z} : Set R)
  let f : E →ₗ[R] R := e.coord 0
  have hf : f (e 0) = 1 := by simp [f]
  have hm : (1 : R) ∈ L := by
    rw [← hf]
    have H := congrArg f (b.sum_repr (e 0))
    rw [← H,map_sum]
    refine L.sum_mem (fun j _ => ?_)
    rw [map_smul,smul_eq_mul,mul_comm]
    exact L.mul_mem_left _ (h j)
  exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp hm)

end
end RationalCurves
