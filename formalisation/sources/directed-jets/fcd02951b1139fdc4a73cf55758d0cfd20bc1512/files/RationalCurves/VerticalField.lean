import RationalCurves.LocalLiftedFrames
import RationalCurves.GeometricPfaffian

/-! The vertical generator kills every function pulled back from
the projective factor. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  [Smooth (overField K X)] {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))
variable {W : (punctured E).Opens}

def axis (W : (punctured E).Opens) := (above E i).inc W 1

theorem axis_zero :
    (projection E i).app W (axis E i W) = 0 := by
  exact ((above E i).exact_sections W _).mpr ⟨1,rfl⟩

theorem differential_zero :
    (Tangent.dRel (overField K X) (overField K X) (τ E)).app W
      ((toFields E i).app W (axis E i W)) = 0 := by
  have h := congrArg (fun f => (Scheme.Modules.Hom.app f W) (axis E i W))
    (Tangent.square (overField K X) (overField K X) (τ E) i)
  refine h.trans ?_
  change ((Scheme.Modules.pullback (π₂ E)).map i).app W
      ((projection E i).app W (axis E i W)) = 0
  rw [axis_zero]
  exact map_zero (((Scheme.Modules.pullback (π₂ E)).map i).app W).hom

theorem annihilate {A : X.Opens} (a : W ≤ π₂ E ⁻¹ᵁ A) (x : Γ(X,A)) :
    Pfaffian.pair (toFields E i) (Tangent.d (π₁ E) (((π₂ E).appLE _ W a).hom x))
      (axis E i W) = 0 := by
  have := Omega_isFiniteType (overField K X)
  have := isLocallyFree_omega_of_smooth (overField K X)
  refine (Tangent.directional (overField K X) (overField K X) (τ E) a
    ((toFields E i).app W (axis E i W)) x).symm.trans ?_
  exact (congrArg (Tangent.test (F := Omega (overField K X)) (π₂ E) a (Tangent.d (overField K X) x))
    (differential_zero E i)).trans (map_zero _)

end
end RationalCurves.Cone
