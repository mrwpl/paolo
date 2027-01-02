import RationalCurves.JetAlgebra.ActualPuncturedParameter
import RationalCurves.JetAlgebra.ProperPolynomialExtension

/-! Project the actual punctured-cone parameter and extend by properness
to P1. The original field structure and marked point are retained. This
does not yet assert nonconstancy or rationality of its image. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  [f.IsOver (Spec (CommRingCat.of K))]
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

theorem fullCharacter_projective_parameter (b : ℕ)
    (β : fullAffineJetRing X C f V ((fullJetData X).system.δ*b) →+* K)
    (hβ : β.comp (fullAffineJetFieldMap X C f V ((fullJetData X).system.δ*b)) = RingHom.id K)
    (hI : fullAffineHighIdeal X C f U V hf ha ((fullJetData X).system.δ*b) b ≤ RingHom.ker β) :
    let α := β.comp (fullAffineJetBaseMap X C f V ((fullJetData X).system.δ*b))
    let αX := α.comp (f.appLE U.1 V.1 hf).hom
    let P := fullCharacterPolynomial X C f U V hf ha ((fullJetData X).system.δ*b) β
    ∃ p : Polynomial K, p ≠ 0 ∧
      ∃ o : AffinePoint.space K ⟶ Extension.patch p,
        o ≫ Extension.onLine p = Extension.origin K ∧
      ∃ h : Extension.patch p ⟶ Cone.punctured (fullJetData X).equations,
        h ≫ Cone.embed (fullJetData X).equations =
          (Cone.vector (fullConeLine X) U.2 a ((Extension.scalars p).comp αX)
            (algebraMap (Polynomial K) (Localization.Away p) ∘ P)).left ∧
        o ≫ h = (AffinePoint.point V.2 α ≫ f) ≫ Cone.seed (fullJetData X).equations ∧
        h ≫ Cone.π₁ (fullJetData X).equations =
          AffinePoint.point U.2 ((Extension.scalars p).comp αX) ∧
      ∃ φ : ProjectiveLine K ⟶ X.toScheme,
        Extension.inclusion p ≫ φ = h ≫ Cone.π₂ (fullJetData X).equations ∧
        φ ≫ Cone.overField K X.toScheme = ProjectiveLine K ↘ Spec (CommRingCat.of K) ∧
        o ≫ Extension.inclusion p ≫ φ = AffinePoint.point V.2 α ≫ f := by
  let k := (fullJetData X).system.δ*b
  let α := β.comp (fullAffineJetBaseMap X C f V k)
  let αX := α.comp (f.appLE U.1 V.1 hf).hom
  letI : IsProper (Cone.overField K X.toScheme) := IsProjectiveOver.isProper X.projective
  obtain ⟨p,hp,o,ho,h,hc,h₀,hfirst⟩ := fullCharacter_punctured_map X C f U V hf ha b β hβ hI
  have hα : α.comp (Cone.fieldOn K V.1) = RingHom.id K := hβ
  have hαX : αX.comp (Cone.fieldOn K U.1) = RingHom.id K := by
    dsimp only [αX]
    rw [RingHom.comp_assoc,Cone.scalar_pull (K := K) (g := f)
      (inferInstance : f.IsOver (Spec (CommRingCat.of K))).1 hf]
    exact hα
  have he : Cone.π₁ (fullJetData X).equations ≫ Cone.overField K X.toScheme =
      Cone.π₂ (fullJetData X).equations ≫ Cone.overField K X.toScheme := by
    rw [Cone.π₁,Cone.π₂,Category.assoc,Category.assoc,CategoryTheory.Limits.pullback.condition]
  have hfield : (h ≫ Cone.π₂ (fullJetData X).equations) ≫ Cone.overField K X.toScheme =
      Spec.map (CommRingCat.ofHom (Extension.scalars p)) := by
    rw [Category.assoc,← he,← Category.assoc,hfirst,← AffinePoint.change_ring,Category.assoc,
      RationalCurves.Specialize.above_field U.2 αX hαX,Category.comp_id]
  obtain ⟨φ,hφ,hφfield⟩ := proper_polynomial_parameter p hp (h ≫ Cone.π₂ (fullJetData X).equations) hfield
  refine ⟨p,hp,o,ho,h,hc,h₀,hfirst,φ,hφ,hφfield,?_⟩
  rw [hφ,← Category.assoc,h₀,Category.assoc,Cone.seed_right,Category.comp_id]

end
end RationalCurves.JetAlgebra
