import RationalCurves.DirectedTest

/-! The finite form test is polynomial evaluation on an arbitrary
infinitesimal velocity. First use normalized chart coordinates. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

open Tangent EtaleChart

namespace Projective
variable {K : Type u} [Field K] {N n m : ℕ} {X W Y : Scheme.{u}}
  {s : X ⟶ base K} {j : X ⟶ ProjectiveSpace N K} {hj : j ≫ proj K N = s}
  {A : (ProjectiveSpace N K).Opens} {B : W.Opens}
  {t : Y ⟶ base K} (p : W ⟶ Limits.pullback t s)

theorem formPull_value (a : B ≤ right t s p ⁻¹ᵁ (j ⁻¹ᵁ A)) (e : j ≫ proj K N = s)
    {l : Fin (N+1)} (hl : A ≤ Projective.D K l)
    {R : Type v} [CommRing R] {α : Γ(W,B) →+* R}
    (z : Γ(Omega (left t s p),B) →ₛₗ[α] R) (ω : EulerForm K (Fin (N+1)) n) :
    let ρ := coordRing (right t s p ≫ j) a hl
    let w := fun b => ρ (ratio K l b)
    z (formPull p a e ((cot K N).res hl (expression ω l))) =
      ω.value (α.comp (ρ.comp (scalarOn K l))) (α ∘ w)
        (fun i => z (Tangent.d (left t s p) (w i))) := by
  intro ρ w
  change z (formPull p a e (sectionRes (cot K N) hl (expression ω l))) = _
  unfold expression EulerForm.value
  rw [map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ,diff_res,map_smulₛₗ,map_smulₛₗ,smul_eq_mul,formPull_diff]
  refine congrArg (· * z (Tangent.d (left t s p) (w i))) ?_
  change α (ρ (divided l (ω.coeff i) (ω.homogeneous i))) = _
  rw [pull_divided,MvPolynomial.map_eval₂Hom]
  rfl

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
theorem BoundedSystem.test_normal :
    let ρ := coordRing (right t s p ≫ j) a hl
    let w := fun u => ρ (ratio K l u)
    c.Directed z ↔ ∀ j, (D.polynomial j).value (α.comp (ρ.comp (scalarOn K l)))
      (α ∘ w) (fun i => z (Tangent.d (left t s p) (w i))) = 0 := by
  intro ρ w
  rw [D.test_forms p c a ha hl C b z]
  exact forall_congr' fun j => iff_of_eq (congrArg (· = 0)
    (formPull_value p a hj hl z (D.polynomial j)))

end Projective
end
end RationalCurves
