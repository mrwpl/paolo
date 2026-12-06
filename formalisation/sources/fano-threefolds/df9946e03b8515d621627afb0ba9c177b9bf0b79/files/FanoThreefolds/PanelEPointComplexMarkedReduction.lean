import FanoThreefolds.PanelEResidualMarkedWitness
import FanoThreefolds.PanelEPointModelGeometry
import FanoThreefolds.PanelEPointMarkedModel
import FanoThreefolds.PanelEPointMarkedImageTriangle
import FanoThreefolds.PanelEPointMarkedModelsOrder
import FanoThreefolds.PanelEPointCoefficientMarkedStalk
import FanoThreefolds.PanelEPointOriginalIso
import FanoThreefolds.PanelEPointPowerPresentation
import FanoThreefolds.PanelEResidualSmallAmpleModelComparison
import FanoThreefolds.CubicTransport

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart IsLocalRing
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveFromSections

noncomputable section
namespace FanoThreefolds.PanelE
open PointProjAtlas
universe u

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PointProjAtlas.chartAlgebra recognitionDivisorInvertible

private theorem canonical_line {k : Type*} [Field k] {X : Scheme}
    (s : X ⟶ Spec (.of k)) [p : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) : Stacks.Ample.IsInvertibleModule X (canonicalBundle s) := by
  letI : MMP.Mori.IsVariety k s := p.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  exact Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3

/-- Failure of generation on the supplied threefold produces a genuine smooth
projective complex threefold whose own complete anticanonical base has dimension
at most one and a closed point of order at least two. No rank or index comparison
for the auxiliary complex variety is needed. -/
theorem anticanonicalFailure_has_complex_doubled_stalk
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [pr : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI inv := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ D : X.picardGroup, X.picardClass A cls = r • D} 1 →
    ¬ GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) →
    ∃ (Y : Scheme.{0}) (t : Y ⟶ Spec (.of ℂ)) (projectiveY : IsProjectiveVariety ℂ t)
      (smoothY : Smooth t) (dy : topologicalKrullDim Y = 3),
      let B := sheafDual (canonicalBundle t)
      letI := @PanelG.threefoldAnticanonicalInvertible ℂ _ Y t projectiveY smoothY dy
      Scheme.Modules.IsAmple Y B ∧ topologicalKrullDim (fixedCompleteBaseIdeal B).subscheme ≤ 1 ∧
      ∃ y : Y, IsClosed ({y} : Set Y) ∧ AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal B) y ≤
        maximalIdeal (Y.presheaf.stalk y)^2 := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : IsIntegral X := pr.toIsVariety.toIsIntegral
  letI : Stacks.Ample.IsInvertibleModule X (canonicalBundle s) := canonical_line s dim
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun amp rho idx fails => ?_
  obtain ⟨baseDim,_,_,x,closed,twice,r,pos,n,j,jClosed,jbase,⟨power⟩⟩ :=
    anticanonicalFailure_polarized_marked_witness s dim amp rho idx fails
  letI : IsClosedImmersion j := jClosed
  obtain ⟨i,hx,a,E,fld,algClosed,char,count,incl,toComplex,m,d,F,v,point,coords,_,e,triangle⟩ :=
    pointBase_exists_small_marked_presentation j x closed
  letI : Field E := fld
  letI : IsAlgClosed E := algClosed
  letI : CharZero E := char
  letI : Algebra E k := incl.toAlgebra
  letI : Algebra E ℂ := toComplex.toAlgebra
  let G := extendForms d F (algebraMap E k)
  let H := extendForms d F (algebraMap E ℂ)
  let jG := atlasInclusion d G
  let tG := atlasStructure d G
  let tE := atlasStructure d F
  let tC := atlasStructure d H
  have planeTriangle : e.hom ≫ jG = j := triangle
  have overBase : e.hom ≫ tG = s :=
    (Category.assoc e.hom jG (projToSpecCoeff k n)).symm.trans
      ((congrArg (· ≫ projToSpecCoeff k n) planeTriangle).trans jbase)
  have back : e.inv ≫ s = tG := by rw [← overBase,e.inv_hom_id_assoc]
  obtain ⟨⟨prE,smE,dimE⟩,⟨prC,smC,dimC⟩⟩ :=
    geometry_of_original_equation_model d F k ℂ s dim e overBase
  obtain ⟨prG,integralG,dimG⟩ := threefoldGeometryOverIso e.symm tG s back pr dim
  letI : IsProjectiveVariety E tE := prE
  letI : IsProjectiveVariety k tG := prG
  letI : IsProjectiveVariety ℂ tC := prC
  letI : Smooth tE := smE
  letI : Smooth tG := by
    rw [← back]
    infer_instance
  letI : Smooth tC := smC
  letI : IsIntegral (atlasScheme d G) := integralG
  letI : IsProper tG := isProper_of_isProjectiveMorphism tG prG.isProjective
  letI : Stacks.Ample.IsInvertibleModule _ (canonicalBundle tE) := canonical_line tE dimE
  letI : Stacks.Ample.IsInvertibleModule _ (canonicalBundle tG) := canonical_line tG dimG
  letI : Stacks.Ample.IsInvertibleModule _ (canonicalBundle tC) := canonical_line tC dimC
  letI : Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d F) := PanelG.threefoldAnticanonicalInvertible tE dimE
  letI : Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d G) := PanelG.threefoldAnticanonicalInvertible tG dimG
  letI : Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d H) := PanelG.threefoldAnticanonicalInvertible tC dimC
  let hG := pointBase_power_on_equation_presentation s tG j jG e overBase planeTriangle r power
  obtain ⟨⟨hE⟩,_⟩ := SmallAmpleAtlas.anticanonical_power_hyperplane_descends d F k r pos hG
  obtain ⟨_,ampleC⟩ := SmallAmpleAtlas.anticanonical_power_hyperplane_ascends d F ℂ r pos hE
  obtain ⟨_,dimensions,orders⟩ := pointBase_transport_polarization e (atlasAnticanonical d G) A
    (pointBase_anticanonicalIso s tG e overBase)
  have smallC : topologicalKrullDim (fixedCompleteBaseIdeal (atlasAnticanonical d H)).subscheme ≤ 1 := by
    have toComplexDim : topologicalKrullDim (fixedCompleteBaseIdeal (atlasAnticanonical d F)).subscheme =
        topologicalKrullDim (fixedCompleteBaseIdeal (atlasAnticanonical d H)).subscheme :=
      completeBase_dimension_coefficientExtension d F ℂ
    have toOriginalDim : topologicalKrullDim (fixedCompleteBaseIdeal (atlasAnticanonical d F)).subscheme =
        topologicalKrullDim (fixedCompleteBaseIdeal (atlasAnticanonical d G)).subscheme :=
      completeBase_dimension_coefficientExtension d F k
    exact (toComplexDim.symm.trans (toOriginalDim.trans dimensions.symm)).le.trans baseDim
  obtain ⟨markedG,b,primeB,valueB⟩ :=
    pointBase_marked_image_of_triangle j jG e planeTriangle i x hx ((algebraMap E k) ∘ v) a point coords
  obtain ⟨y,_,_,closedY,_,_,compared⟩ :=
    exists_mark_between_coefficient_extensions d F k ℂ i v (e.hom x) markedG b primeB valueB
  have originalDouble := (orders x 2).1 twice
  exact ⟨atlasScheme d H,tC,prC,smC,dimC,ampleC,smallC,y,closedY,(compared 2).2 originalDouble⟩

end FanoThreefolds.PanelE
