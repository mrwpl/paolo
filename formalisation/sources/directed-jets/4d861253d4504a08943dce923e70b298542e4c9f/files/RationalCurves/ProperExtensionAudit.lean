import RationalCurves.ExtendParameter

/-! Extension from every nonempty principal open of K[t] with the exact chart. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

theorem extend_parameter_expanded {K : Type u} [Field K] (p : Polynomial K)
    {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of K))] [IsProper (Y ↘ Spec (CommRingCat.of K))]
    (hp : p ≠ 0) (g : Spec (CommRingCat.of (Localization.Away p)) ⟶ Y)
    (hg : g ≫ Y ↘ Spec (CommRingCat.of K) = Spec.map (CommRingCat.ofHom
      ((algebraMap (Polynomial K) (Localization.Away p)).comp Polynomial.C))) :
    ∃ φ : ProjectiveLine K ⟶ Y,
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away p))) ≫
        Spec.map (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.toCommRingCatIso.hom ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of K)).inv ≫ ProjectiveLine.stdChart K)
        ≫ φ = g ∧
      φ ≫ Y ↘ Spec (CommRingCat.of K) = ProjectiveLine K ↘ Spec (CommRingCat.of K) :=
  parameter p hp g hg

#check extend_parameter_expanded
#check Extension.at_stalk
#check Extension.full_domain
#check Extension.extends_from_open
#print axioms Extension.at_stalk
#print axioms Extension.full_domain
#print axioms Extension.extends_from_open
#print axioms Extension.Line
#print axioms Extension.chart
#print axioms Extension.chart_over
#print axioms Extension.patch
#print axioms Extension.onLine
#print axioms Extension.inclusion
#print axioms Extension.scalars
#print axioms Extension.inclusion_over
#print axioms Extension.parameter
#print axioms extend_parameter_expanded
end
end RationalCurves
