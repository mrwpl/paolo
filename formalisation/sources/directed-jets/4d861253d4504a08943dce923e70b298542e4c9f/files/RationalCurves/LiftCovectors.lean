import RationalCurves.LiftIsSplit
import RationalCurves.DifferentialEvaluation
import RationalCurves.CoordinateDualSections

/-! Pulling down a field and evaluating it on a form computes the
pairing on the relative space. Obtain the lifts needed for a change
of coefficients by smoothness and affineness. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Tangent

variable {X B S W : Scheme.{u}} (t : B ⟶ S) (s : X ⟶ S)
  (p : W ⟶ Limits.pullback t s) {A : W.Opens} {U : X.Opens}
  (a : A ≤ right t s p ⁻¹ᵁ U)

def onForms : Γ(Omega s,U) →ₛₗ[((right t s p).appLE U A a).hom]
    Γ(Omega (left t s p),A) where
  toFun ω := (differential t s p).app A
    (pullbackSectionsOn (right t s p) (Omega s) U A a ω)
  map_add' x y := by rw [map_add,map_add]
  map_smul' r x := by rw [pullbackSectionsOn_smul_native,Scheme.Modules.Hom.app_smul]

theorem onForms_d (x : Γ(X,U)) : onForms t s p a (d s x) =
    d (left t s p) (((right t s p).appLE U A a).hom x) := differential_d t s p a x

variable [Smooth s] [Smooth p] [Smooth t]

theorem evaluate_rel (z : Γ(fields (left t s p),A)) (ω : Γ(Omega s,U)) :
    letI := Omega_isFiniteType s
    letI := isLocallyFree_omega_of_smooth s
    evaluate (right t s p) a ((dRel t s p).app A z) ω =
      dualPair z le_rfl (onForms t s p a ω) := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  change dualPair ((dRel t s p ≫ (dualPull (right t s p) (Omega s)).hom).app A z)
    le_rfl (pullbackSectionsOn (right t s p) _ U A a ω) = _
  rw [dRel_comp]
  rfl

theorem lift_coordinate (hA : IsAffineOpen A) {n : ℕ} (b : BundleFrame (Omega s) U (Fin n)) :
    ∃ l : Fin n → (Γ(Omega (left t s p),A) →ₗ[Γ(W,A)] Γ(W,A)),
      ∀ j x, l j (onForms t s p a x) = ((right t s p).appLE U A a).hom
        ((b.basis U le_rfl).repr x j) := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  have := fields_lf (left t s p)
  have := isQuasicoherent_of_isLocallyFree (fields (left t s p))
  have := target_lf t s p
  have := isQuasicoherent_of_isLocallyFree (target t s p)
  have := dRel_epi t s p
  choose z hz using fun j : Fin n => Stacks01y1Aux.surjective_app_of_epi (dRel t s p) hA
    (pullbackSectionsOn (right t s p) (fields s) U A a (b.covector j))
  refine ⟨fun j => dualPair (z j) le_rfl,fun j x => ?_⟩
  rw [← evaluate_rel t s p a,hz]
  exact test_along (right t s p) a x (b.covector j)

end Tangent
end
end RationalCurves
