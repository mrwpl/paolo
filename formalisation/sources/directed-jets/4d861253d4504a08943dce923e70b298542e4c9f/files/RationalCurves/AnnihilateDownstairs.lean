import RationalCurves.DirectedTest

/-! Test a functional on the target chart itself against the
finite list of equations coming from the ambient embedding. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves.Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Tangent
variable {K : Type u} [Field K] {N n : ℕ} {X : Scheme.{u}}
  {s : X ⟶ base K} {j : X ⟶ ProjectiveSpace N K} {hj : j ≫ proj K N = s}
  {A : (ProjectiveSpace N K).Opens} {R : Type v} [CommRing R]
  {l : Fin (N+1)} {α : Γ(X,j ⁻¹ᵁ A) →+* R}

variable [Smooth s] {V : X.Modules} [V.IsCoherent] {i : V ⟶ fields s} [Mono i]
  [IsClosedImmersion j] (E : BoundedSystem s j hj i)

theorem BoundedSystem.test_target (ha : IsAffineOpen A) (hl : A ≤ D K l)
    (z : Γ(Omega s,j ⁻¹ᵁ A) →ₛₗ[α] R)
    (h : ∀ u, z ((Pfaffian.differential (proj K N) s j hj).app A
      ((cot K N).res hl (expression (E.polynomial u) l))) = 0) :
    ∀ x, (Pfaffian.transpose i).app (j ⁻¹ᵁ A) x = 0 → z x = 0 := by
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  intro x hx
  obtain ⟨y,rfl⟩ := Pfaffian.differential_surjective (proj K N) s j hj ha x
  obtain ⟨v,hy⟩ := (E.affine_exact ha hl y).mp hx
  rw [← hy,map_sum,map_sum]
  exact Finset.sum_eq_zero fun u _ => by
    rw [Pfaffian.differential_smul,map_smulₛₗ,h,smul_zero]

end
end RationalCurves.Projective
