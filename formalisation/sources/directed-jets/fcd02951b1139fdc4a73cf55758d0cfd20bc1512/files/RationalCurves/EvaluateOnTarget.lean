import RationalCurves.EulerOnTarget
import RationalCurves.ImageChartRing

/-! The coefficients of the ambient equations use the original field.
With this identification one can test all conormal sections on X. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

open Projective
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)



theorem coefficients :
    ((d.e.emb.app A.ambient).hom.comp (restriction A.standard)).comp
      (scalarOn K A.l) = fieldOn K A.target := by
  have ha : A.target ≤ d.e.emb ⁻¹ᵁ D K A.l :=
    Scheme.Hom.preimage_mono d.e.emb A.standard
  have hρ : (d.e.emb.app A.ambient).hom.comp (restriction A.standard) =
      (d.e.emb.appLE (D K A.l) _ ha).hom := by
    have h := congrArg CommRingCat.Hom.hom (d.e.emb.map_appLE (le_refl A.target)
      (homOfLE A.standard).op)
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h
  rw [hρ]
  exact scalar_pull (K := K) (g := d.e.emb) d.e.over ha

theorem euler_suffices {R : Type*} [CommRing R] (g : Γ(X,A.target) →+* R)
    (z : Γ(Omega (overField K X),A.target) →ₛₗ[g] R)
    (h : ∀ u, (d.system.polynomial u).value (g.comp (fieldOn K A.target))
      (g ∘ A.ratioOn) (fun j => z (Tangent.d (overField K X) (A.ratioOn j))) = 0) :
    ∀ x, (Pfaffian.transpose i).app A.target x = 0 → z x = 0 := by
  apply d.system.test_target A.affine A.standard z
  intro u
  have he := descend_expression d.e.over A.standard z (d.system.polynomial u)
  dsimp only at he
  rw [A.coefficients] at he
  exact he.trans (h u)

end Data.Chart
end
end RationalCurves.Cone
