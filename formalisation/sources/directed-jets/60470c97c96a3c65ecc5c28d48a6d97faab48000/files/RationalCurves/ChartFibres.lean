import RationalCurves.PolynomialSystem
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Right exactness at the fibre. No flatness or smoothness of the
residue-field map is needed. We can use any algebra of test values. -/

open AlgebraicGeometry CategoryTheory TensorProduct
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem change_kernel {A M Q J : Type*} [CommRing A] [AddCommGroup M] [AddCommGroup Q]
    [Module A M] [Module A Q] (f : M →ₗ[A] Q) (hf : Function.Surjective f)
    (w : J → M) (hw : LinearMap.ker f = Submodule.span A (Set.range w))
    (R : Type*) [CommRing R] [Algebra A R] :
    LinearMap.ker (f.baseChange R) = Submodule.span R (Set.range fun j => (1 : R) ⊗ₜ[A] w j) := by
  have he : Function.Exact ((LinearMap.ker f).subtype.baseChange R) (f.baseChange R) := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact R f.exact_subtype_ker_map hf
  rw [he.linearMap_ker_eq]
  change (LinearMap.ker f).baseChange R = _
  rw [hw, Submodule.baseChange_span, ← Set.range_comp']
  <;> rfl

def linearSections {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) (A : X.Opens) :
    Γ(M,A) →ₗ[Γ(X,A)] Γ(N,A) := (f.val.app (.op A)).hom

variable {K : Type u} [Field K] {N r : ℕ} {Y : Scheme.{u}}
  {q : Y ⟶ base K} {j : Y ⟶ ProjectiveSpace N K} [IsClosedImmersion j]
  {hj : j ≫ proj K N = q} {V : Y.Modules} [V.IsCoherent]
  {i : V ⟶ dualSheaf (Omega q)} {l : Fin (N+1)}
  {A : (ProjectiveSpace N K).Opens} {U : Y.Opens}

theorem BoundedSystem.evaluated (B : BoundedSystem q j hj i)
    (hA : IsAffineOpen A) (h : A ≤ D K l) (E : Pfaffian.SplitFrame i U r) (he : j ⁻¹ᵁ A ≤ U)
    (R : Type*) [CommRing R] [Algebra Γ(ProjectiveSpace N K,A) R] :
    let f := (linearSections (Pfaffian.restrictCovectors (proj K N) q j hj i) A).baseChange R
    let w := fun a => (1 : R) ⊗ₜ[Γ(ProjectiveSpace N K,A)]
      ((cot K N).res h (expression (B.polynomial a) l))
    Function.Exact (Finsupp.linearCombination R w) f ∧ Function.Surjective f := by
  let g := (linearSections (Pfaffian.restrictCovectors (proj K N) q j hj i) A)
  have hg : Function.Surjective g :=
    Pfaffian.restriction_surjective (proj K N) q j hj E hA he
  refine ⟨LinearMap.exact_iff.mpr ?_, LinearMap.baseChange_surjective R hg⟩
  rw [Finsupp.range_linearCombination]
  refine change_kernel g hg (fun a => (cot K N).res h (expression (B.polynomial a) l)) ?_ R
  ext s
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact B.affine_exact hA h s

end
end RationalCurves.Projective
