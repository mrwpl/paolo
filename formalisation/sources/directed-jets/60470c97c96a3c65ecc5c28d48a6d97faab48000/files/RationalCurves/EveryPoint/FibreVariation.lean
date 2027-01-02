import RationalCurves.EveryPoint.LocalChart

/-! On the chart of the second projection the tuple satisfies the
actual projective ratio relations. The nonzero minor gives one ratio
outside the whole coefficient field. -/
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
theorem local_family [IsDomain R] [IsLocalRing R] [IsLocalHom s] (ht' : t ≠ 0) :
    ∃ δ : Γ(X,A.target) →+* R,
      point A.target_affine δ ≫ overField K X =
        point A.c.baseAffine (k.comp α) ≫ overField K X ∧
      Spec.map (CommRingCat.ofHom s) ≫ point A.target_affine δ = point A.c.baseAffine α ∧
      (∀ j, eval₂RingHom k t (Q j) =
        eval₂RingHom k t (Q A.l) * δ (A.ratioOn j)) ∧
      ∃ j, ∀ a : F, δ (A.ratioOn j) ≠ k a := by
  obtain ⟨β,h₁,h₀,hw⟩ := A.local_lift α Q hQ s k t hk ht
  let δ := β.comp A.second
  have hf : point A.c.affine β ≫ π₂ d.equations = point A.target_affine δ :=
    along _ _ _ A.above β
  have hfrac (j) : eval₂RingHom k t (Q j) =
      eval₂RingHom k t (Q A.l) * δ (A.ratioOn j) := by
    change (eval₂RingHom _ _ ∘ Q) j = (eval₂RingHom _ _ ∘ Q) A.l * _
    rw [← hw]
    simp only [Function.comp_apply,A.cross j,map_mul,δ,RingHom.comp_apply]
  refine ⟨δ,?_,?_,hfrac,?_⟩
  · have he : π₁ d.equations ≫ overField K X = π₂ d.equations ≫ overField K X := by
      rw [π₁,π₂,Category.assoc,Category.assoc,Limits.pullback.condition]
    rw [← hf,Category.assoc,← he,← Category.assoc,h₁]
  · rw [← hf,← Category.assoc,h₀,Category.assoc,seed_right,Category.comp_id]
  · obtain ⟨j,hj⟩ := hQ.2.2.2.2.2
    refine ⟨j,fun a ha => hj ?_⟩
    have e : Q j = Q A.l * Polynomial.C a := by
      apply coordinate_injective s k t hk ht ht'
      rw [map_mul,hfrac,ha]
      exact congrArg _ (eval₂_C ..).symm
    have ht₀ : α (A.seedValues j) = α (A.seedValues A.l) * a := by
      rw [← hQ.1 j,e,Polynomial.coeff_mul_C,hQ.1]
    rw [e,ht₀,map_mul]
    ring

end Data.Chart
end
end RationalCurves.Cone
