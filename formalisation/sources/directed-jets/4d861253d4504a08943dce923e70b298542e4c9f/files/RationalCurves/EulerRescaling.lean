import RationalCurves.PolynomialAnnihilator

/-! Evaluation over arbitrary rings of functions. For a variable scale c,
the product rule adds a radial term, which vanishes by the Euler identity.
In particular the statement applies over rings of truncated jets. -/

open MvPolynomial
namespace RationalCurves.EulerForm
noncomputable section

variable {K R I : Type*} [Field K] [CommRing R] [Fintype I] {e : ℕ} (k : K →+* R)

theorem homogeneous_over {p : MvPolynomial I K} (hp : p.IsHomogeneous e) (v : I → R) (c : R) :
    eval₂Hom k (fun i => c * v i) p = c^e * eval₂Hom k v p := by
  change p.eval₂ k _ = c^e * p.eval₂ k v
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he : ∑ i, a i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp ha)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he]
  ring

variable (b : EulerForm K I e)

def value (z v : I → R) : R := ∑ i, eval₂Hom k z (b.coeff i) * v i

theorem value_radial (z : I → R) : b.value k z z = 0 := by
  have h := congrArg (eval₂Hom k z) b.euler
  simpa only [value, map_sum, map_zero, map_mul, eval₂Hom_X', mul_comm] using h

theorem leibniz (x : I → R) (c : R) (D : R → R)
    (mul : ∀ a b, D (a*b) = a * D b + b * D a) :
    b.value k (fun i => c * x i) (fun i => D (c * x i)) =
      c^(e+1) * b.value k x (fun i => D (x i)) := by
  calc
    _ = c^(e+1) * b.value k x (fun i => D (x i)) + c^e * D c * b.value k x x := by
      unfold value
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [homogeneous_over k (b.homogeneous i), mul c, pow_succ]
      ring
    _ = _ := by rw [b.value_radial, mul_zero, add_zero]

theorem normalized_iff (x z : I → R) (c : R) (u : IsUnit c)
    (hz : ∀ i, z i = c * x i) (D : R → R)
    (mul : ∀ a b, D (a*b) = a * D b + b * D a) :
    b.value k z (fun i => D (z i)) = 0 ↔ b.value k x (fun i => D (x i)) = 0 := by
  rw [funext hz, leibniz k b x c D mul]
  exact (u.pow _).mul_right_eq_zero

end
end RationalCurves.EulerForm
