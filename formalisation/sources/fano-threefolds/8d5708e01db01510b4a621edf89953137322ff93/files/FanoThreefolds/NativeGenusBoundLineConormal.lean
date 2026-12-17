import FanoThreefolds.NativeGenusBoundConicBundle
import FanoThreefolds.NativeGenusBoundProductGeometry
import StacksFrontier.AlgebraicGeometry.Conormal.DegreeOne
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.GeometricGenusNormalizationBound
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.ProjectiveLine

/-! The degree of the conormal of the closed centre, computed from
adjunction on the given smooth curve. For a polarized line it is one. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Line

attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance conormalTensor (C : Scheme.{u}) :
    MonoidalCategory C.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal C.sheaf.obj C.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {C Y : Scheme.{u}}

private theorem degree_relation (t : C ⟶ Spec (.of k)) [IsProper t] (d : topologicalKrullDim C ≤ 1)
    (L D W : C.Modules) [a : Stacks.Ample.IsInvertibleModule C L]
    [b : Stacks.Ample.IsInvertibleModule C D] [c : Stacks.Ample.IsInvertibleModule C W]
    (ev : L ⊗ (D ⊗ W) ≅ 𝟙_ C.Modules) :
    invertibleCurveDegree k t d L + (invertibleCurveDegree k t d D + invertibleCurveDegree k t d W) = 0 := by
  let R := invertibleCurveDegreeHom k t d
  let il := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 a
  let idet := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 b
  let iw := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 c
  let ip := Stacks.SheafOfModules.isInvertible_schemeTensor C D W idet iw
  have rel : pointLineClass L + (pointLineClass D + pointLineClass W) = 0 := by
    have eq := (Stacks.SheafOfModules.picardClass_schemeTensor C L
      (Stacks.SheafOfModules.schemeTensor C D W) il ip).symm.trans
      ((C.picardClass_eq_zero_iff _ _).2 ⟨ev⟩)
    exact (congrArg (pointLineClass L + ·)
      (Stacks.SheafOfModules.picardClass_schemeTensor C D W idet iw).symm).trans eq
  have applyR := congrArg R rel
  rw [map_add,map_add,map_zero] at applyR
  have ml : R (pointLineClass L) = invertibleCurveDegree k t d L :=
    invertibleCurveDegreeHom_picardClass k t d L il
  have md : R (pointLineClass D) = invertibleCurveDegree k t d D :=
    invertibleCurveDegreeHom_picardClass k t d D idet
  have mw : R (pointLineClass W) = invertibleCurveDegree k t d W :=
    invertibleCurveDegreeHom_picardClass k t d W iw
  rwa [ml,md,mw] at applyR

private theorem canonical_degree [IsAlgClosed k] [IsIntegral C]
    (t : C ⟶ Spec (.of k)) [IsProper t] [SmoothOfRelativeDimension 1 t]
    (d : topologicalKrullDim C ≤ 1) :
    let W := Scheme.Hom.relativeDifferentialForms t 1
    letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms t 1
    invertibleCurveDegree k t d W = 2 * (genus t : ℤ) - 2 := by
  let W := Scheme.Hom.relativeDifferentialForms t 1
  letI : Stacks.Ample.IsInvertibleModule C W :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms t 1
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k t
  obtain ⟨dual⟩ := Stacks.Duality.nonempty_dualizingSheafOverField_iso_relativeDifferentials t
  let e : W ≅ Stacks.Duality.dualizingSheafOverField t :=
    Scheme.Modules.exteriorPowerOneIsoSelf t.relativeDifferentials ≪≫ dual.symm
  letI : Stacks.Ample.IsInvertibleModule C (Stacks.Duality.dualizingSheafOverField t) :=
    Stacks.UFDExtensionGlobal.isInvertible_of_iso e inferInstance
  exact (invertibleCurveDegree_eq_of_iso k t d e).trans
    (invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k t d)

set_option maxHeartbeats 550000 in
theorem conormal_degree [IsAlgClosed k] [IsIntegral C]
    (p : Y ⟶ Spec (.of k)) [v : IsProjectiveVariety k p] [Smooth p]
    (dy : topologicalKrullDim Y = 3) (i : C ⟶ Y) [IsClosedImmersion i]
    [Smooth (i ≫ p)] (d : topologicalKrullDim C = 1) :
    let H := sheafDual (canonicalBundle p)
    letI := PanelG.threefoldAnticanonicalInvertible p dy
    letI := isInvertible_pullbackObj i H
    let V := Stacks.Conormal.conormalSheafDegreeOne i
    ∃ rank : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} V 2,
      @curveDegree k _ C (i ≫ p) _ d.le V 2 rank =
        2 - 2 * (genus (i ≫ p) : ℤ) -
        invertibleCurveDegree k (i ≫ p) d.le ((Scheme.Modules.pullback i).obj H) := by
  letI : MMP.Mori.IsVariety k p := v.toIsVariety
  letI : IsVariety k (i ≫ p) := {}
  letI : MMP.Mori.IsVariety k (i ≫ p) := inferInstanceAs (IsVariety k (i ≫ p))
  letI : IsCurve k (i ≫ p) := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := d }
  letI : SmoothOfRelativeDimension 3 p := MMP.Intersection.smoothOfRelativeDimension_of_isVariety p 3 dy
  letI : SmoothOfRelativeDimension 1 (i ≫ p) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety (i ≫ p) 1 d
  let K := canonicalBundle p
  let H := sheafDual K
  let L := (Scheme.Modules.pullback i).obj H
  let W := Scheme.Hom.relativeDifferentialForms (i ≫ p) 1
  let E : C.Modules := Stacks.Conormal.conormalSheaf i
  let V : C.Modules := Stacks.Conormal.conormalSheafDegreeOne i
  let D := Scheme.Modules.exteriorPower E 2
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible p dy
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj i H
  letI : Stacks.Ample.IsInvertibleModule C W :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms (i ≫ p) 1
  letI r : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2 :=
    Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension i p 3 1
  letI rank : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} V 2 :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u,u,u} (Stacks.Conormal.conormalDegreeOneIso i) r
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} D 1 :=
    Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self E 2
  letI : Stacks.Ample.IsInvertibleModule C D :=
    (Stacks.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one C.toRingedSpace D).toAlgebraicGeometry
  letI : Stacks.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property K :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ K).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms p 3)
  let adj : (Scheme.Modules.pullback i).obj K ≅ D ⊗ W :=
    (PanelG.RegularCut.conormalAdjunction_proved (Spec (.of k)) Y C i p 2 1).some
  let ev : H ⊗ K ≅ 𝟙_ Y.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation Y.sheaf.obj Y.ringCatSheaf.property K)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation Y.sheaf.obj Y.ringCatSheaf.property K)
  let prod : L ⊗ (D ⊗ W) ≅ 𝟙_ C.Modules :=
    whiskerLeftIso L adj.symm ≪≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i H K).symm ≪≫
      (Scheme.Modules.pullback i).mapIso ev ≪≫ Scheme.Modules.pullbackUnitIso i
  have sum := degree_relation (i ≫ p) d.le L D W prod
  have kw : invertibleCurveDegree k (i ≫ p) d.le W = 2 * (genus (i ≫ p) : ℤ) - 2 :=
    canonical_degree (i ≫ p) d.le
  refine ⟨rank,?_⟩
  have degree : curveDegree k (i ≫ p) d.le V 2 = invertibleCurveDegree k (i ≫ p) d.le D :=
    (curveDegree_eq_of_iso k (i ≫ p) d.le 2 (Stacks.Conormal.conormalDegreeOneIso i).symm).trans
      ((curveDegree_eq_curveDegree_exteriorPower_of_isProper k (i ≫ p) d.le 2 E).trans
        (invertibleCurveDegree_eq_curveDegree k (i ≫ p) d.le D).symm)
  refine degree.trans ?_
  change invertibleCurveDegree k (i ≫ p) d.le D =
    2 - 2 * (genus (i ≫ p) : ℤ) - invertibleCurveDegree k (i ≫ p) d.le L
  omega

private theorem iso_degree (t : C ⟶ Spec (.of k)) [IsProper t]
    (q : Y ⟶ Spec (.of k)) [IsProper q] (e : C ≅ Y) (eq : e.hom ≫ q = t)
    (d : topologicalKrullDim C = 1) (dy : topologicalKrullDim Y = 1)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M]
    (pol : (Scheme.Modules.pullback e.hom).obj M ≅ L) :
    invertibleCurveDegree k t d.le L = invertibleCurveDegree k q dy.le M := by
  let h := invertibleCurveDegreeHom k t d.le
  have cls : schemePullbackClassHom e.hom (pointLineClass M) = pointLineClass L :=
    DelPezzo.CubicPicard.pullbackClass_of_iso e.hom M L _ _ pol
  have value : h (pointLineClass L) = invertibleCurveDegree k t d.le L :=
    invertibleCurveDegreeHom_picardClass k t d.le L _
  exact value.symm.trans ((congrArg h cls.symm).trans
    ((invertibleCurveDegreeHom_schemePullbackClass_of_isIso k e.hom eq dy.le d.le
      (pointLineClass M)).trans (invertibleCurveDegreeHom_picardClass k q dy.le M _)))

set_option maxHeartbeats 450000 in
theorem line_centre [IsAlgClosed k]
    (s : Y ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3)
    (i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = projToSpecCoeff k 1)
    (pol : (Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
      twistingSheaf (polyGrading k 1) 1) :
    let H := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let f := i.ker.subschemeι
    letI := isInvertible_pullbackObj f H
    let V := Stacks.Conormal.conormalSheafDegreeOne f
    IsIntegral i.ker.subscheme ∧ Smooth (f ≫ s) ∧
      ∃ (d : topologicalKrullDim i.ker.subscheme = 1)
        (r : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} V 2),
        invertibleCurveDegree k (f ≫ s) d.le ((Scheme.Modules.pullback f).obj H) = 1 ∧
        @curveDegree k _ _ (f ≫ s) _ d.le V 2 r = 1 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let q := projToSpecCoeff k 1
  let H := sheafDual (canonicalBundle s)
  let T : P.Modules := twistingSheaf (polyGrading k 1) 1
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : Smooth q := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 1
  letI : IsProper s := isProper_of_isProjectiveMorphism s v.isProjective
  let f := i.ker.subschemeι
  let e : i.ker.subscheme ≅ P := (asIso i.toImage).symm
  letI : Nonempty i.ker.subscheme := ⟨e.inv (genericPoint P)⟩
  letI integral : IsIntegral i.ker.subscheme := isIntegral_of_isOpenImmersion e.hom
  have comm : e.hom ≫ i = f := (asIso i.toImage).inv_comp_eq.mpr i.toImage_imageι.symm
  have face : e.hom ≫ q = f ≫ s := by rw [← comm,Category.assoc,tri]
  letI smooth : Smooth (f ≫ s) := by rw [← face]; infer_instance
  have dp : topologicalKrullDim P = 1 := PanelG.RegularCut.polynomialProj_dimension k 1
  have d : topologicalKrullDim i.ker.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans dp
  have zero : genus (f ≫ s) = 0 := by
    rw [← face,genus_comp_iso_eq k q e]
    exact Stacks.Curves.genus_projToSpecCoeff_one k
  letI := isInvertible_pullbackObj f H
  let p : (Scheme.Modules.pullback e.hom).obj T ≅ (Scheme.Modules.pullback f).obj H :=
    (Scheme.Modules.pullback e.hom).mapIso pol.symm ≪≫
      (Scheme.Modules.pullbackComp e.hom i).app H ≪≫ (Scheme.Modules.pullbackCongr comm).app H
  have deg : invertibleCurveDegree k (f ≫ s) d.le ((Scheme.Modules.pullback f).obj H) = 1 :=
    (iso_degree (f ≫ s) q e face d dp _ T p).trans (Conic.line_degree k)
  obtain ⟨rank,number⟩ := conormal_degree s dy f d
  refine ⟨integral,smooth,d,rank,deg,?_⟩
  exact number.trans (by rw [zero,deg]; norm_num)

end FanoThreefolds.PanelE.GenusBound.Line
