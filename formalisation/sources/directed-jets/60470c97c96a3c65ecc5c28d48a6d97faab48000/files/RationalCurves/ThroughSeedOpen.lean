import RationalCurves.NeighbourhoodOfZero
import RationalCurves.PolynomialOnImage

/-! Choose a parameter open on which the cone point stays on the
selected chart. -/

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
    (α : Γ(X,A.c.base) →+* K)
    (Q : Fin (d.N+1) → Polynomial K)

theorem neighbourhood (z : Line K ⟶ (Z d.equations).left)
    (hz : Extension.origin K ≫ z =
      (point A.c.baseAffine α ≫ seed d.equations) ≫ (puncture d.equations).ι) :
    ∃ p : Polynomial K, p ≠ 0 ∧
      ∃ o : space K ⟶ patch p, o ≫ onLine p = Extension.origin K ∧
      ∃ h : patch p ⟶ punctured d.equations, ⊤ ≤ h ⁻¹ᵁ A.c.domain ∧
        h ≫ (puncture d.equations).ι = onLine p ≫ z := by
  let a := A.c.domain.ι ≫ (puncture d.equations).ι
  have h0 (x) : Extension.origin K x ∈ z ⁻¹ᵁ a.opensRange := by
    change (Extension.origin K ≫ z) x ∈ Set.range a
    rw [hz]
    have hm : (point A.c.baseAffine α ≫ seed d.equations) x ∈ A.c.domain :=
      A.c.section_mem (lands _ _ (show x ∈ ⊤ from trivial))
    exact ⟨⟨_,hm⟩, rfl⟩
  obtain ⟨p,hp,h,o,ho⟩ := near_zero _ h0
  have hr : Set.range (onLine p ≫ z) ⊆ Set.range a := by
    rintro _ ⟨y,rfl⟩
    exact h y
  let u := IsOpenImmersion.lift a (onLine p ≫ z) hr
  refine ⟨p,hp,o,ho,u ≫ A.c.domain.ι,?_,?_⟩
  · rw [Scheme.Hom.comp_preimage]
    simp
  · rw [Category.assoc]
    exact IsOpenImmersion.lift_fac a _ hr

end Data.Chart
end
end RationalCurves.Cone
