import RationalCurves.JetAlgebra.ActualProjectiveParameter
import RationalCurves.JetAlgebra.PolynomialParameterNonconstant
import RationalCurves.JetAlgebra.NonradialPolynomial

/-! The actual surviving jet character gives an actual nonconstant
original-field map from P1 to X, with its marked point exactly the original
affine curve point. The actual radial ideal is used to prove nonconstancy. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {K : Type u} [Field K] [IsAlgClosed K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  [f.IsOver (Spec (CommRingCat.of K))]
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

theorem fullCharacter_nonconstant_parameter (b : ℕ)
    (β : fullAffineJetRing X C f V ((fullJetData X).system.δ*b) →+* K)
    (hβ : β.comp (fullAffineJetFieldMap X C f V ((fullJetData X).system.δ*b)) = RingHom.id K)
    (hI : fullAffineHighIdeal X C f U V hf ha ((fullJetData X).system.δ*b) b ≤ RingHom.ker β)
    (hJ : ¬fullAffineRadialIdeal X C f U V hf ha ((fullJetData X).system.δ*b) b ≤ RingHom.ker β) :
    ∃ φ : ProjectiveLine K ⟶ X.toScheme,
      φ ≫ Cone.overField K X.toScheme = ProjectiveLine K ↘ Spec (CommRingCat.of K) ∧
      (∃ z z', φ z ≠ φ z') ∧
      ∃ q : AffinePoint.space K ⟶ ProjectiveLine K,
        q ≫ φ = AffinePoint.point V.2
          (β.comp (fullAffineJetBaseMap X C f V ((fullJetData X).system.δ*b))) ≫ f := by
  let k := (fullJetData X).system.δ*b
  let α := β.comp (fullAffineJetBaseMap X C f V k)
  let αX := α.comp (f.appLE U.1 V.1 hf).hom
  let s := α ∘ fullCurveSeedValues X C f U V hf ha
  let P := fullCharacterPolynomial X C f U V hf ha k β
  letI : IsProper (Cone.overField K X.toScheme) := IsProjectiveOver.isProper X.projective
  obtain ⟨p,hp,o,ho,h,hc,h₀,hfirst,φ,hφ,hφfield,hmark⟩ :=
    fullCharacter_projective_parameter X C f U V hf ha b β hβ hI
  have hα : α.comp (Cone.fieldOn K V.1) = RingHom.id K := hβ
  have hαX : αX.comp (Cone.fieldOn K U.1) = RingHom.id K := by
    dsimp only [αX]
    rw [RingHom.comp_assoc,Cone.scalar_pull (K := K) (g := f)
      (inferInstance : f.IsOver (Spec (CommRingCat.of K))).1 hf]
    exact hα
  have hpoint : AffinePoint.point V.2 α ≫ f = AffinePoint.point U.2 αX :=
    AffinePoint.along V.2 f U.2 hf α
  have hseed : (AffinePoint.point U.2 αX ≫ Cone.seed (fullJetData X).equations) ≫
      Cone.embed (fullJetData X).equations =
      (Cone.vector (fullConeLine X) U.2 a αX s).left := by
    calc
      _ = ((AffinePoint.point V.2 α ≫ f) ≫ Cone.seed (fullJetData X).equations) ≫
          Cone.embed (fullJetData X).equations :=
        congrArg (fun q => (q ≫ Cone.seed (fullJetData X).equations) ≫
          Cone.embed (fullJetData X).equations) hpoint.symm
      _ = _ := by
        rw [Category.assoc,Cone.seed_tot]
        exact (Category.assoc _ _ _).trans (fullSeedVector_at_point X C f U V hf ha α)
  have hminor : ∃ i j, Polynomial.C (s i) * P j ≠ Polynomial.C (s j) * P i :=
    fullCharacterPolynomial_nonradial X C f U V hf ha k b β hJ
  have hn := projective_parameter_nonconstant (fullJetData X).equations U.2 ha αX hαX
    s P p hp o h hc hseed (h₀.trans (congrArg (fun q => q ≫ Cone.seed (fullJetData X).equations) hpoint))
    φ hφ hφfield hminor
  refine ⟨φ,hφfield,hn,o ≫ Extension.inclusion p,?_⟩
  exact (Category.assoc _ _ _).trans hmark

end
end RationalCurves.JetAlgebra
