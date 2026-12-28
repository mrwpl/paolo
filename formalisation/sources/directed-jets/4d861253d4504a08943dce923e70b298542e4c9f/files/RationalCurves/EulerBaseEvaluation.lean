import RationalCurves.EulerRescaling
import RationalCurves.ProjectiveConstants

/-! On the chart z_l ≠ 0 the divided homogeneous section evaluates to
the same polynomial on (z_i / z_l). -/

open CategoryTheory AlgebraicGeometry MvPolynomial
universe u
namespace RationalCurves.Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {K : Type u} [Field K] {N n : ℕ} (l : Fin (N+1))

abbrev scalarOn (K : Type u) [Field K] {N : ℕ} (l : Fin (N+1)) :
    K →+* Γ(ProjectiveSpace N K,D K l) :=
  (scalars (D K l)).comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

theorem eval_at_variables :
    eval₂Hom ((fraction K N).comp C) (fun a => z K a) = fraction K N := by
  ext <;> simp [z]

theorem eval_divided (p : Coord K N) (hp : p.IsHomogeneous n) :
    divided l p hp = eval₂Hom (scalarOn K l) (ratio K l) p := by
  apply atPrime_injective K l
  rw [atPrime_divided,map_eval₂Hom]
  have hs : (atPrime (origin_mem K l)).comp (scalarOn K l) = (fraction K N).comp C :=
    RingHom.ext (fun c => eval_constant (origin_mem K l) c)
  have hz : (fun a => atPrime (origin_mem K l) (ratio K l a)) =
      (fun a => (z K l)⁻¹ * z K a) := by
    funext a
    rw [ratio_eval, div_eq_mul_inv, mul_comm]
  rw [hs,hz,EulerForm.homogeneous_over _ hp,eval_at_variables,inv_pow,div_eq_mul_inv,mul_comm]

theorem pull_divided {R : Type*} [CommRing R] (h : Γ(ProjectiveSpace N K,D K l) →+* R)
    (p : Coord K N) (hp : p.IsHomogeneous n) :
    h (divided l p hp) = eval₂Hom (h.comp (scalarOn K l)) (fun a => h (ratio K l a)) p := by
  rw [eval_divided,map_eval₂Hom]

end
end RationalCurves.Projective
