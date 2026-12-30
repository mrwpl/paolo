import RationalCurves.TwistedEquations
import RationalCurves.ThickenedPoints

/-! The equations give the lift to the twisted cone. For infinitesimal
families with centre in the puncture the same holds for the puncture. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open AffinePoint
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  {U : X.Opens} (h : IsAffineOpen U) (v : Γ(M e,U))
  {R : Type u} [CommRing R] (α : Γ(X,U) →+* R) (x : Fin (N+1) → R)

abbrev inclusion : (Z E).left ⟶ (tot (M e) N).left :=
  (ideal E).subschemeι

def embed : punctured E ⟶ (tot (M e) N).left :=
  (puncture E).ι ≫ inclusion E

instance embed_mono : Mono (embed E) := by
  unfold embed inclusion
  infer_instance

theorem embed_over : embed E ≫ (tot (M e) N).hom = π₁ E := by
  rw [over_X,embed,Category.assoc]
  rfl

theorem cone_points {Y : Scheme.{u}} (f : Y ⟶ (tot (M e) N).left) :
    ideal E ≤ f.ker ↔ ∃ g : Y ⟶ (Z E).left, g ≫ inclusion E = f := by
  constructor
  · intro e'
    refine ⟨IsClosedImmersion.lift (ideal E).subschemeι f ?_,?_⟩
    · rwa [Scheme.IdealSheafData.ker_subschemeι]
    · exact IsClosedImmersion.lift_fac _ _ _
  · rintro ⟨g,rfl⟩
    have t := Scheme.Hom.le_ker_comp g (ideal E).subschemeι
    rwa [Scheme.IdealSheafData.ker_subschemeι] at t

theorem puncture_lift {k : ℕ} (f : space (Jets.Trunc R (k+1)) ⟶ (tot (M e) N).left)
    (y : space R ⟶ punctured E) (e' : Jets.closed k ≫ f = y ≫ embed E) :
    ideal E ≤ f.ker ↔ ∃ g : space (Jets.Trunc R (k+1)) ⟶ punctured E,
      g ≫ embed E = f ∧ Jets.closed k ≫ g = y := by
  rw [cone_points]
  constructor
  · rintro ⟨z,rfl⟩
    have eq : Jets.closed k ≫ z = y ≫ (puncture E).ι := by
      apply (cancel_mono (inclusion E)).mp
      rw [Category.assoc,Category.assoc]
      exact e'
    have a : ⊤ ≤ z ⁻¹ᵁ puncture E := by
      apply Jets.through k
      rw [eq,Scheme.Hom.comp_preimage]
      simp
    have hs : Set.range z ⊆ Set.range (puncture E).ι := by
      rintro _ ⟨t,rfl⟩
      exact ⟨⟨z t,a (show t ∈ ⊤ from trivial)⟩,rfl⟩
    refine ⟨IsOpenImmersion.lift (puncture E).ι z hs,?_,?_⟩
    · rw [embed,← Category.assoc,IsOpenImmersion.lift_fac]
    · apply (cancel_mono (puncture E).ι).mp
      rw [Category.assoc,IsOpenImmersion.lift_fac,eq]
  · rintro ⟨g,rfl,_⟩
    exact ⟨g ≫ (puncture E).ι,Category.assoc _ _ _⟩

end Cone
end
end RationalCurves
