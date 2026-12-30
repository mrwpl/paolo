import RationalCurves.TestEquations
import RationalCurves.ChartVelocity

/-! A moving common scale contributes only the radial term, killed
by Euler's identity. In particular this applies over the order-k
truncation with the nonconstant scale evaluated along an arc. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace EulerForm

theorem relative_scale {K A : Type u} {I : Type*} [Field K] [CommRing A] [Fintype I]
    {R : Type v} [CommRing R] {n : ℕ} (k : K →+* R) (ω : EulerForm K I n)
    (α : A →+* R) (w : I → A) (c : A) (D : A → R)
    (h : ∀ x y, D (x*y) = α x * D y + α y * D x) :
    ω.value k (fun i => α (c*w i)) (fun i => D (c*w i)) =
      (α c)^(n+1) * ω.value k (α ∘ w) (fun i => D (w i)) := by
  calc
    _ = (α c)^(n+1) * ω.value k (α ∘ w) (fun i => D (w i)) +
        (α c)^n * D c * ω.value k (α ∘ w) (α ∘ w) := by
      unfold value
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, Function.comp_def]
      rw [homogeneous_over k (ω.homogeneous i), h c, pow_succ]
      ring
    _ = _ := by rw [ω.value_radial, mul_zero, add_zero]

end EulerForm
open Tangent EtaleChart

namespace Projective
variable {K : Type u} [Field K] {N n m : ℕ} {X W Y : Scheme.{u}}
  {s : X ⟶ base K} {j : X ⟶ ProjectiveSpace N K} {hj : j ≫ proj K N = s}
  {A : (ProjectiveSpace N K).Opens} {B : W.Opens}
  {t : Y ⟶ base K} (p : W ⟶ Limits.pullback t s)

variable {d r : ℕ} [Smooth s] [Smooth t] [Smooth p]
  {V : X.Modules} [V.IsCoherent] {i : V ⟶ fields s} [Mono i] [IsClosedImmersion j]
  (D : BoundedSystem s j hj i)
  {σ : Y ⟶ W} (c : Coordinates (left t s p) σ (incl t s p i) m r)
  (a : c.domain ≤ right t s p ⁻¹ᵁ (j ⁻¹ᵁ A))
  {l : Fin (N+1)} (ha : IsAffineOpen A) (hl : A ≤ Projective.D K l)
  (C : Pfaffian.SplitFrame i (j ⁻¹ᵁ A) d)
  (b : BundleFrame (Omega s) (j ⁻¹ᵁ A) (Fin n))
  {R : Type v} [CommRing R] {α : Γ(W,c.domain) →+* R}
  (z : Γ(Omega (left t s p),c.domain) →ₛₗ[α] R)
include C b ha in
theorem BoundedSystem.test_coordinates (w : Fin (N+1) → Γ(W,c.domain))
    (unit : IsUnit (w l))
    (hw : ∀ b, w b = w l * coordRing (right t s p ≫ j) a hl (ratio K l b)) :
    c.Directed z ↔ ∀ u, (D.polynomial u).value
      (α.comp ((coordRing (right t s p ≫ j) a hl).comp (scalarOn K l)))
      (α ∘ w) (fun b => z (Tangent.d (left t s p) (w b))) = 0 := by
  let ρ := coordRing (right t s p ≫ j) a hl
  let δ := fun x => z (Tangent.d (left t s p) x)
  have hδ (x y : Γ(W,c.domain)) : δ (x*y) = α x * δ y + α y * δ x := by
    have e : Tangent.d (left t s p) (x*y) =
        x • Tangent.d (left t s p) y + y • Tangent.d (left t s p) x :=
      (Omega.universalDerivation (left t s p)).d_mul (X := Opposite.op c.domain) x y
    unfold δ
    rw [e,map_add,map_smulₛₗ,map_smulₛₗ,smul_eq_mul,smul_eq_mul]
  refine (D.test_normal p c a ha hl C b z).trans ?_
  refine forall_congr' fun u => ?_
  have e := (D.polynomial u).relative_scale (α.comp (ρ.comp (scalarOn K l))) α
    (fun j => ρ (ratio K l j)) (w l) δ hδ
  change (D.polynomial u).value _ _ _ = 0 ↔
    (D.polynomial u).value (α.comp (ρ.comp (scalarOn K l))) (α ∘ w) (δ ∘ w) = 0
  conv => rhs; rw [funext hw]
  exact (iff_of_eq (congrArg (· = 0) e) |>.trans (((unit.map α).pow _).mul_right_eq_zero)).symm

end Projective
end
end RationalCurves
