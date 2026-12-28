import RationalCurves.EvaluateDifferential
import RationalCurves.SubbundleCriterion

/-! A generic tangent vector lies in the subbundle if the corresponding
relative differential functional annihilates the conormal equations. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {F : Type*} [Field F] [Algebra K F] {U : X.Opens}
  {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)} {n r : ℕ}

def InFields (i : V ⟶ Tangent.fields (overField K X)) (g : Γ(X,U) →+* F)
    (D : Derivation K F F) : Prop :=
  ∃ m : ℕ, ∃ v : Fin m → Γ(V,U), ∃ t : Fin m → F, ∀ a : Γ(X,U),
    D (g a) = ∑ j, g (Pfaffian.pair i (Tangent.d (overField K X) a) (v j)) * t j

theorem in_fields (ha : IsAffineOpen U) (c : Pfaffian.SplitFrame i U r)
    (g : Γ(X,U) →+* F) (hg : g.comp (fieldOn K U) = algebraMap K F)
    (D : Derivation K F F)
    (hk : ∀ z : Γ(Omega (overField K X),U) →ₛₗ[g] F,
      (∀ a, z (Tangent.d (overField K X) a) = D (g a)) →
      ∀ w, (Pfaffian.transpose i).app U w = 0 → z w = 0) : InFields i g D := by
  obtain ⟨z,hz⟩ := Extension.forms_on_affine ha g hg D
  refine ⟨r,c.fields.basis U le_rfl,fun j => z (c.coframe j),fun a => ?_⟩
  rw [← hz]
  exact Pfaffian.expand_on_frame c z (hk z hz) _

theorem in_full [IsIso i] (ha : IsAffineOpen U) (c : Pfaffian.SplitFrame i U r)
    (B : BundleFrame (Omega (overField K X)) U (Fin n))
    (g : Γ(X,U) →+* F) (hg : g.comp (fieldOn K U) = algebraMap K F)
    (D : Derivation K F F) : InFields i g D := by
  apply in_fields ha c g hg D
  intro z _ w hw
  rw [Pfaffian.full_kernel B w hw,map_zero]

end
end RationalCurves.Cone
