import RationalCurves.DirectedAnnihilator
import RationalCurves.EulerProjection

/-! Test arbitrary infinitesimal velocities using just the fixed finite
list of homogeneous generators on an ambient affine open. -/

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

def formPull (a : B ≤ right t s p ⁻¹ᵁ (j ⁻¹ᵁ A)) (e : j ≫ proj K N = s) :
    Γ(cot K N,A) →ₛₗ[((right t s p ≫ j).appLE A B a).hom] Γ(Omega (left t s p),B) where
  toFun x := onForms t s p a ((Pfaffian.differential (proj K N) s j e).app A x)
  map_add' x y := by rw [map_add,map_add]
  map_smul' r x := by
    rw [Pfaffian.differential_smul,map_smulₛₗ]
    conv => rhs; rw [Scheme.Hom.comp_appLE]
    rfl

theorem formPull_diff (a : B ≤ right t s p ⁻¹ᵁ (j ⁻¹ᵁ A)) (e : j ≫ proj K N = s)
    (v : Γ(ProjectiveSpace N K,A)) :
    formPull p a e (diff v) = Tangent.d (left t s p) (((right t s p ≫ j).appLE A B a).hom v) := by
  have h : (Pfaffian.differential (proj K N) s j e).app A (diff v) =
      Tangent.d s ((j.app A).hom v) :=
    Omega.squareToPushforward_app_d (proj K N) s j (𝟙 (base K)) (by rw [e, Category.comp_id]) A v
  change onForms t s p a ((Pfaffian.differential (proj K N) s j e).app A (diff v)) = _
  rw [h,onForms_d,Scheme.Hom.comp_appLE]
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
theorem BoundedSystem.test_forms :
    c.Directed z ↔ ∀ u, z (formPull p a hj ((cot K N).res hl (expression (D.polynomial u) l))) = 0 := by
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  rw [directed_test t s p C b (ha.preimage j) c a]
  constructor
  · intro hz u
    refine hz _ ((D.affine_exact ha hl _).mpr ?_)
    refine ⟨fun b => if u = b then 1 else 0,?_⟩
    simp
  · intro h x hx
    obtain ⟨y,rfl⟩ := Pfaffian.differential_surjective (proj K N) s j hj ha x
    obtain ⟨v,hy⟩ := (D.affine_exact ha hl y).mp hx
    change z (formPull p a hj y) = 0
    rw [← hy,map_sum,map_sum]
    exact Finset.sum_eq_zero fun u _ => by rw [map_smulₛₗ,map_smulₛₗ,h,smul_zero]

end Projective
end
end RationalCurves
