import RationalCurves.AnnihilateDownstairs

/-! Read a polynomial one-form on X inside the ambient chart. -/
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

def descend (e : j ≫ proj K N = s) (A : (ProjectiveSpace N K).Opens) :
    Γ(cot K N,A) →ₛₗ[(j.app A).hom] Γ(Omega s,j ⁻¹ᵁ A) where
  toFun x := (Pfaffian.differential (proj K N) s j e).app A x
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := Pfaffian.differential_smul _ _ _ _ _ _

theorem descend_diff (e : j ≫ proj K N = s) (v : Γ(ProjectiveSpace N K,A)) :
    descend e A (diff v) = Tangent.d s ((j.app A).hom v) :=
  Omega.squareToPushforward_app_d (proj K N) s j (𝟙 (base K)) (by rw [e,Category.comp_id]) A v

theorem descend_expression (e : j ≫ proj K N = s) (hl : A ≤ D K l)
    (z : Γ(Omega s,j ⁻¹ᵁ A) →ₛₗ[α] R) (ω : EulerForm K (Fin (N+1)) n) :
    let ρ := (j.app A).hom.comp (restriction hl)
    let w := fun b => ρ (ratio K l b)
    z (descend e A ((cot K N).res hl (expression ω l))) =
      ω.value (α.comp (ρ.comp (scalarOn K l))) (α ∘ w)
        (fun i => z (Tangent.d s (w i))) := by
  intro ρ w
  change z (descend e A (sectionRes (cot K N) hl (expression ω l))) = _
  unfold expression EulerForm.value
  rw [map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ,diff_res,map_smulₛₗ,map_smulₛₗ,smul_eq_mul,descend_diff]
  refine congrArg (· * z (Tangent.d s (w i))) ?_
  change α (ρ (divided l (ω.coeff i) (ω.homogeneous i))) = _
  rw [pull_divided,MvPolynomial.map_eval₂Hom]
  rfl

end
end RationalCurves.Projective
