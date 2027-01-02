import RationalCurves.JetAlgebra.ActualPolynomialConeMap
import RationalCurves.JetAlgebra.PolynomialOpenLift

/-! The actual character polynomial map lifts to the punctured cone on
a principal open about zero, preserving both its vector and marked seed. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  [f.IsOver (Spec (CommRingCat.of K))]
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

theorem fullCharacter_punctured_map (b : ℕ)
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
          AffinePoint.point U.2 ((Extension.scalars p).comp αX) := by
  let k := (fullJetData X).system.δ*b
  let α := β.comp (fullAffineJetBaseMap X C f V k)
  let αX := α.comp (f.appLE U.1 V.1 hf).hom
  let P := fullCharacterPolynomial X C f U V hf ha k β
  obtain ⟨z,hz,hzero⟩ := fullCharacter_cone_map X C f U V hf ha b β hβ hI
  obtain ⟨p,hp,o,ho,h,hg,h₀⟩ := polynomial_lift_open (Cone.puncture (fullJetData X).equations)
    z ((AffinePoint.point V.2 α ≫ f) ≫ Cone.seed (fullJetData X).equations)
    (by simpa only [Category.assoc,Cone.seed_tuple] using hzero)
  have hc : h ≫ Cone.embed (fullJetData X).equations =
      (Cone.vector (fullConeLine X) U.2 a ((Extension.scalars p).comp αX)
        (algebraMap (Polynomial K) (Localization.Away p) ∘ P)).left := by
    rw [Cone.embed,← Category.assoc,hg,Category.assoc,hz,Extension.onLine,Cone.vector_change]
    rfl
  refine ⟨p,hp,o,ho,h,hc,h₀,?_⟩
  rw [← Cone.embed_over (fullJetData X).equations,← Category.assoc,hc,Cone.vector_over]

end
end RationalCurves.JetAlgebra
