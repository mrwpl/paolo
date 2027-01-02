import RationalCurves.JetAlgebra.ActualPolynomialEquations
import RationalCurves.JetAlgebra.SeedVectorAtPoint
import RationalCurves.NeighbourhoodOfZero

/-! The actual polynomial tuple defines a morphism of the affine
parameter line into the actual cone. At zero it is exactly the original
tautological seed over the chosen curve point. -/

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

theorem fullCharacter_cone_map (b : ℕ)
    (β : fullAffineJetRing X C f V ((fullJetData X).system.δ*b) →+* K)
    (hβ : β.comp (fullAffineJetFieldMap X C f V ((fullJetData X).system.δ*b)) = RingHom.id K)
    (hI : fullAffineHighIdeal X C f U V hf ha ((fullJetData X).system.δ*b) b ≤ RingHom.ker β) :
    let α := β.comp (fullAffineJetBaseMap X C f V ((fullJetData X).system.δ*b))
    let αX := α.comp (f.appLE U.1 V.1 hf).hom
    let P := fullCharacterPolynomial X C f U V hf ha ((fullJetData X).system.δ*b) β
    ∃ z : Extension.Line K ⟶ (Cone.Z (fullJetData X).equations).left,
      z ≫ Cone.inclusion (fullJetData X).equations =
        (Cone.vector (fullConeLine X) U.2 a (Polynomial.C.comp αX) P).left ∧
      Extension.origin K ≫ z = (AffinePoint.point V.2 α ≫ f) ≫ Cone.tuple (fullJetData X).equations := by
  let k := (fullJetData X).system.δ*b
  let α := β.comp (fullAffineJetBaseMap X C f V k)
  let αX := α.comp (f.appLE U.1 V.1 hf).hom
  let P := fullCharacterPolynomial X C f U V hf ha k β
  have hα : α.comp (Cone.fieldOn K V.1) = RingHom.id K := hβ
  have hαX : αX.comp (Cone.fieldOn K U.1) = RingHom.id K := by
    dsimp only [αX]
    rw [RingHom.comp_assoc,Cone.scalar_pull (K := K) (g := f)
      (inferInstance : f.IsOver (Spec (CommRingCat.of K))).1 hf]
    exact hα
  have he : Cone.ideal (fullJetData X).equations ≤
      (Cone.vector (fullConeLine X) U.2 a (Polynomial.C.comp αX) P).left.ker := by
    apply (Cone.equations (fullJetData X).equations U.2 a (Polynomial.C.comp αX) P ha).mpr
    intro j
    rw [RingHom.comp_assoc,hαX,RingHom.comp_id]
    exact fullCharacterPolynomial_identities X C f U V hf ha b β hβ hI j
  obtain ⟨z,hz⟩ := (Cone.cone_points (fullJetData X).equations _).mp he
  refine ⟨z,hz,?_⟩
  have h₀ : Polynomial.constantCoeff.comp (Polynomial.C.comp αX) = αX := by
    ext x
    simp
  have hP₀ : Polynomial.constantCoeff ∘ P = α ∘ fullCurveSeedValues X C f U V hf ha :=
    funext (fun j => fullCharacterPolynomial_constant X C f U V hf ha k β j)
  apply (cancel_mono (Cone.inclusion (fullJetData X).equations)).mp
  rw [Category.assoc,hz]
  calc
    Extension.origin K ≫ (Cone.vector (fullConeLine X) U.2 a (Polynomial.C.comp αX) P).left =
        (Cone.vector (fullConeLine X) U.2 a αX (α ∘ fullCurveSeedValues X C f U V hf ha)).left := by
      rw [Extension.origin,Cone.vector_change,h₀,hP₀]
    _ = AffinePoint.point V.2 α ≫ (fullSeedToTotal X C f).left :=
      (fullSeedVector_at_point X C f U V hf ha α).symm
    _ = ((AffinePoint.point V.2 α ≫ f) ≫ Cone.tuple (fullJetData X).equations) ≫
        Cone.inclusion (fullJetData X).equations := by
      rw [fullSeedToTotal_left]
      simp only [Category.assoc]

end
end RationalCurves.JetAlgebra
