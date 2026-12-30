import RationalCurves.VaryingImage

/-! Distinguish actual points by the kernel at the generic point and
the kernel at zero. No use of a derivative to test nonconstancy. -/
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

namespace Parametrization
variable {A} (T : A.Parametrization)

theorem retraction :
    ∃ ρ : Localization.Away T.p →+* K, ρ.comp (scalars T.p) = RingHom.id K := by
  obtain ⟨a,ha⟩ := Spec.map_surjective T.o
  have h : a.hom.comp (algebraMap (Polynomial K) (Localization.Away T.p)) =
      Polynomial.constantCoeff := by
    have hv := T.origin_eq
    rw [← ha,onLine,← Spec.map_comp,Extension.origin] at hv
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hv)
  refine ⟨a.hom,?_⟩
  rw [scalars,← RingHom.comp_assoc,h]
  apply RingHom.ext
  intro c
  simp

theorem moves : ∃ a b, T.φ a ≠ T.φ b := by
  have : IsDomain (Localization.Away T.p) := Localization.Away.isDomain T.np
  obtain ⟨ρ,hρ⟩ := T.retraction
  obtain ⟨j,hj⟩ := T.pull_varies
  let q : Γ(X,A.target) := A.ratioOn j
  let c := ρ (T.pull q)
  let b := q - fieldOn K A.target c
  have eb : T.pull b = T.pull q - scalars T.p c := by
    unfold b
    rw [map_sub]
    exact congrArg (T.pull q - ·) (DFunLike.congr_fun T.pull_field c)
  let y : patch T.p := Spec.map (CommRingCat.ofHom ρ) (⊥ : PrimeSpectrum K)
  let z : patch T.p := (⊥ : PrimeSpectrum (Localization.Away T.p))
  refine ⟨Extension.inclusion T.p y,Extension.inclusion T.p z,fun e => hj c ?_⟩
  change (Extension.inclusion T.p ≫ T.φ) y = (Extension.inclusion T.p ≫ T.φ) z at e
  rw [T.diagram] at e
  have he : Spec.map (CommRingCat.ofHom T.pull) y =
      Spec.map (CommRingCat.ofHom T.pull) z := A.target_affine.fromSpec.isOpenEmbedding.injective e
  have hm : b ∈ (Spec.map (CommRingCat.ofHom T.pull) y).asIdeal := by
    change ρ (T.pull b) ∈ (⊥ : Ideal K)
    rw [Ideal.mem_bot,eb,map_sub,sub_eq_zero]
    exact (DFunLike.congr_fun hρ c).symm
  rw [he] at hm
  change T.pull b ∈ (⊥ : Ideal (Localization.Away T.p)) at hm
  rwa [Ideal.mem_bot,eb,sub_eq_zero] at hm

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
