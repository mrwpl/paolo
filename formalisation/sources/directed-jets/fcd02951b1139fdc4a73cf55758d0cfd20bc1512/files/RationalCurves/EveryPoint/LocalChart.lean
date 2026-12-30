import RationalCurves.EveryPoint.LocalCone

/-! The closed point of the local parameter scheme hits the seed,
so its entire spectrum lies in the prescribed punctured affine. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
set_option maxRecDepth 4500

open AffinePoint EveryPoint
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r b : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)
    {F R : Type u} [Field F] [CommRing R]
    (α : Γ(X,A.c.base) →+* F) (Q : Fin (d.N+1) → Polynomial F)
    (hQ : A.ExtendedSolution (α.comp (fieldOn K A.c.base)) α b Q)
    (s : R →+* F) (k : F →+* R) (t : R) (hk : s.comp k = RingHom.id _) (ht : s t = 0)
open Polynomial

include hQ hk ht in
theorem local_lift [IsLocalRing R] [IsLocalHom s] :
    ∃ β : Γ(punctured d.equations,A.c.domain) →+* R,
      point A.c.affine β ≫ π₁ d.equations = point A.c.baseAffine (k.comp α) ∧
      Spec.map (CommRingCat.ofHom s) ≫ point A.c.affine β =
        point A.c.baseAffine α ≫ seed d.equations ∧
      β ∘ A.w = eval₂RingHom k t ∘ Q := by
  obtain ⟨z,hz,h₀⟩ := A.local_cone α Q hQ s k t hk ht
  let a := A.c.domain.ι ≫ (puncture d.equations).ι
  have hm : z (IsLocalRing.closedPoint R) ∈ a.opensRange := by
    let x := IsLocalRing.closedPoint F
    have hc : Spec.map (CommRingCat.ofHom s) x = IsLocalRing.closedPoint R :=
      IsLocalRing.comap_closedPoint s
    rw [← hc,← Scheme.Hom.comp_apply,h₀]
    have h : (point A.c.baseAffine α ≫ seed d.equations) x ∈ A.c.domain :=
      A.c.section_mem (lands _ _ (show x ∈ ⊤ from trivial))
    exact ⟨⟨_,h⟩, rfl⟩
  have hr : Set.range z ⊆ Set.range a := by
    rintro _ ⟨y,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map z.continuous).mem_open a.opensRange.isOpen hm
  let u := IsOpenImmersion.lift a z hr
  let h := u ≫ A.c.domain.ι
  have hw : ⊤ ≤ h ⁻¹ᵁ A.c.domain := by
    rw [show h = u ≫ A.c.domain.ι from rfl,Scheme.Hom.comp_preimage]
    simp
  have he : h ≫ (puncture d.equations).ι = z := by
    rw [show h = u ≫ A.c.domain.ι from rfl,Category.assoc]
    exact IsOpenImmersion.lift_fac a _ hr
  let β := read h hw
  have e : point A.c.affine β = h := point_read A.c.affine h hw
  have h₁ : point A.c.affine β ≫ embed d.equations =
      (vector (M d.e) A.c.baseAffine A.generator (k.comp α) (eval₂RingHom k t ∘ Q)).left := by
    rw [e,embed,← Category.assoc,he,hz]
  have ha : point A.c.affine β ≫ π₁ d.equations = point A.c.baseAffine (k.comp α) := by
    refine (congrArg (point A.c.affine β ≫ ·) (embed_over d.equations)).symm.trans ?_
    rw [← Category.assoc,h₁,vector_over]
  refine ⟨β,ha,?_,?_⟩
  · apply (cancel_mono (puncture d.equations).ι).mp
    rw [e,Category.assoc,he,h₀]
  · apply vector_inj (M d.e) A.c.baseAffine _ (k.comp α) A.frame
    exact (A.to_vector _ β ha).symm.trans h₁

end Data.Chart
end
end RationalCurves.Cone
