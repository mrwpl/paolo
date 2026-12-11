import FanoThreefolds

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MMP.Mori
open FanoThreefolds FanoThreefolds.PanelE

universe u

#check doubledPoint_product_lc_average_schemeZero
#check exists_proper_logZero_sameCentre.{u}
#check exists_normal_minimal_centre_with_extension

example {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {f : X ⟶ Spec (.of k)}
    {n : ℕ} {K : Divisor X} {B : QDivisor X} (p : IsPairWith f n K B)
    {v : DivisorOver k f} (a : IsDiscrepancy f n K B v (-1)) :
    ∃ w : DivisorOver k f, w.center = v.center ∧
      MMP.Intersection.IsLogDiscrepancy f n B.toRDivisor w 0 :=
  exists_proper_logZero_sameCentre p a

example {Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (g : Y ⟶ Spec (.of ℂ)) (pr : IsProjectiveMorphism g)
    {n : ℕ} {K M : Divisor Y} {B : QDivisor Y} (lc : IsLcPair g n K B)
    (eff : B.IsEffective) (cart : M.IsCartier)
    (amp : (Divisor.toQDivisor M - (Divisor.toQDivisor K + B)).IsAmple)
    (v : DivisorOver ℂ g) (disc : IsDiscrepancy g n K B v (-1)) :
    ∃ C : IrreducibleCloseds Y, (C : Set Y) ⊆ v.center ∧
      let J := Scheme.IdealSheafData.vanishingIdeal (⟨(C : Set Y), C.isClosed⟩ : Closeds Y)
      IsIntegral J.subscheme ∧ IsNormal J.subscheme ∧
      Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app
        M.divisorialSheaf).val.app (op ⊤)) ∧
      (∃ w : DivisorOver ℂ g, MMP.Intersection.IsLogDiscrepancy g n B.toRDivisor w 0 ∧
        Set.range J.subschemeι = (w.center : Set Y)) ∧
      ∀ w : DivisorOver ℂ g, MMP.Intersection.IsLogDiscrepancy g n B.toRDivisor w 0 →
        (w.center : Set Y) ⊆ Set.range J.subschemeι → (w.center : Set Y) = Set.range J.subschemeι :=
  exists_normal_minimal_centre_with_extension g pr lc eff cart amp v disc

#print axioms FanoThreefolds.PanelE.productDatum_zero_boundary_schemeZero
#print axioms FanoThreefolds.PanelE.doubledPoint_product_lc_average_schemeZero
#print axioms FanoThreefolds.PanelE.anticanonicalFailure_product_lc_average_schemeZero
#print axioms FanoThreefolds.PanelE.residualMixed_product_gaps
#print axioms FanoThreefolds.PanelE.PointProjAtlas.actualDualCoordinates_restrict
#print axioms FanoThreefolds.PanelE.exists_proper_logZero_sameCentre
#print axioms FanoThreefolds.PanelE.exists_normal_minimal_centre_with_extension
#print axioms MMP.Mori.IsLcPair.finite_lcCentres_and_isNormal_of_minimal
#print axioms MMP.Mori.isZero_Hgroup_kernel_unit_and_surjective_of_isAmple_sub

#print axioms FanoThreefolds.PanelE.LcCentre.support_and_integral
#print axioms FanoThreefolds.PanelE.LcCentre.discrepancy_neg_one_of_logZero
#print axioms FanoThreefolds.PanelE.LcCentre.normal_of_minimal_divisor
#print axioms FanoThreefolds.PanelE.LcCentre.restriction_on_one_centre

namespace OriginalSectionComparison

open Stacks.HomogeneousIdeal Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

universe v

#check @completeAnticanonicalSections_of_equations

/- The groups on each side are the actual sections of the dual of the third relative forms,
over the two independently sized fields, on the schemes defined by these equations. -/
example {E : Type u} [Field E] (L : Type v) [Field L] [Algebra E L]
    {n m : ℕ} (d : Fin m → ℕ) (F : ∀ b, polyGrading E n (d b)) :
    let FL : ∀ b, polyGrading L n (d b) := fun b =>
      ⟨MvPolynomial.map (algebraMap E L) (F b).val, (F b).property.map _⟩
    let s := quotientInclusion (equationsIdeal d F) ≫ projToSpecCoeff E n
    let t := quotientInclusion (equationsIdeal d FL) ≫ projToSpecCoeff L n
    Nonempty (L ⊗[E] ↑(globalSectionsOverField E s (sheafDual (Scheme.Hom.relativeDifferentialForms s 3))) ≃ₗ[L]
      ↑(globalSectionsOverField L t (sheafDual (Scheme.Hom.relativeDifferentialForms t 3)))) :=
  ⟨(completeAnticanonicalSections_of_equations d F L).choose⟩

end OriginalSectionComparison

#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeAnticanonicalSections_of_equations
#print axioms FanoThreefolds.PanelE.PointProjAtlas.localChange_restrict
#print axioms FanoThreefolds.PanelE.PointProjAtlas.localChange_wedge
#print axioms FanoThreefolds.PanelE.PointProjAtlas.ChartGluing.sectionEquiv_restrict
#print axioms FanoThreefolds.PanelE.PointProjAtlas.ChartGluing.comparison
#print axioms FanoThreefolds.PanelE.PointProjAtlas.ChartGluing.sectionEquiv_wedge
#print axioms FanoThreefolds.PanelE.PointProjAtlas.ChartGluing.equationChart_ringMap
#print axioms FanoThreefolds.PanelE.PointProjAtlas.ChartGluing.equationLeft
#print axioms FanoThreefolds.PanelE.PointProjAtlas.ChartGluing.equationRight
#print axioms FanoThreefolds.PanelE.PointProjAtlas.atlasLocalComparison
#print axioms FanoThreefolds.PanelE.PointProjAtlas.atlasLocalComparison_piece
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_atlasCompleteSectionsEquiv
#print axioms FanoThreefolds.PanelE.PointProjAtlas.ChartGluing.wedgeLaw_of_chart
#print axioms FanoThreefolds.PanelE.PointProjAtlas.ChartGluing.equationChart_wedge
#print axioms FanoThreefolds.PanelE.PointProjAtlas.ChartGluing.completeWedgeLaw_of_pieces
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeWedgeLaw_of_equations
