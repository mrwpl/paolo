import RationalCurves.PolynomialProjectivization

/-! The homomorphism from the coordinate ring of the X chart to
the localized parameter ring and its values on affine ratios. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

open AffinePoint Extension
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)

abbrev target := d.e.emb ⁻¹ᵁ A.ambient
theorem target_affine : IsAffineOpen A.target := A.affine.preimage d.e.emb

def ratioOn (j : Fin (d.N+1)) : Γ(X,A.target) :=
  (d.e.emb.app A.ambient).hom (restriction A.standard (Projective.ratio K A.l j))

abbrev second := ((π₂ d.equations).appLE A.target A.c.domain A.above).hom

theorem second_scalar :
    A.second.comp (fieldOn K A.target) = A.c.φ.comp (fieldOn K A.c.base) := by
  have e : (overField K X).appLE ⊤ A.target le_top ≫
      (π₂ d.equations).appLE _ _ A.above = (overField K X).appLE ⊤ A.c.base le_top ≫
      (π₁ d.equations).appLE _ _ A.c.overBase := by
    rw [Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
    have h : π₂ d.equations ≫ overField K X = π₁ d.equations ≫ overField K X := by
      unfold π₂ π₁
      rw [Category.assoc,Category.assoc,Limits.pullback.condition]
    rw [h]
  exact congrArg (fun t => t.hom.comp (toGlobal (R := K))) e

theorem cross (j : Fin (d.N+1)) : A.w j = A.w A.l * A.second (A.ratioOn j) := by
  have h := (scale_tuple d.equations A.trivialize A.above A.standard).2 j
  unfold Projective.coordRing at h
  rw [Scheme.Hom.comp_appLE] at h
  exact h

namespace Parametrization
variable {A} (T : A.Parametrization)

def pull := T.β.comp A.second

theorem diagram :
    Extension.inclusion T.p ≫ T.φ = point A.target_affine T.pull :=
  T.realizes.trans (along A.c.affine (π₂ d.equations) A.target_affine A.above T.β)

theorem base_map :
    T.β.comp A.c.φ = (scalars T.p).comp T.α := by
  apply point_inj A.c.baseAffine
  exact (along A.c.affine (π₁ d.equations) A.c.baseAffine A.c.overBase T.β).symm.trans T.first

theorem pull_field : T.pull.comp (fieldOn K A.target) = scalars T.p := by
  rw [pull,RingHom.comp_assoc,A.second_scalar,← RingHom.comp_assoc,T.base_map,
    RingHom.comp_assoc,T.field,RingHom.comp_id]

theorem fraction (j : Fin (d.N+1)) :
    algebraMap (Polynomial K) (Localization.Away T.p) (T.Q j) =
      algebraMap (Polynomial K) (Localization.Away T.p) (T.Q A.l) * T.pull (A.ratioOn j) := by
  change (algebraMap _ _ ∘ T.Q) j = (algebraMap _ _ ∘ T.Q) A.l * _
  rw [← T.entries]
  simp only [Function.comp_apply,A.cross j,map_mul,pull,RingHom.comp_apply]

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
