import DelPezzo.MinimalDelPezzoPicardPair
import StacksFrontier.AlgebraicGeometry.EulerCharIso.SchemeIsoDegree
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpaceCocycle
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneIsProjectiveSpace
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.Curves.Models.MinimalModelNumericalType

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo

/-- The intersection pairing detects divisibility on the polynomial projective
plane: its Picard generator restricts to a line bundle of degree one on a line. -/
theorem hasSaturatedPicardIntersection_projectivePlane (k : Type u) [Field k] :
    HasSaturatedPicardIntersection (projToSpecCoeff k 2) := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let s := projToSpecCoeff k 2
  let p := projToSpecCoeff k 1
  let H := twistingSheaf (polyGrading k 2) (1 : ℤ)
  let H₁ := twistingSheaf (polyGrading k 1) (1 : ℤ)
  letI : IsProper s := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 2
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 2
  letI : IsIntegral (projectiveLineProj k) := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : AlgebraicGeometry.IsVariety k s := {}
  letI : Smooth s := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 2
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal P := isNormal_of_isRegular _ (isRegular_of_smooth_over_field s)
  letI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace s
  letI : SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 H :=
    Stacks.PicardUFD.isInvertible_twistingSheaf k 2 1
  letI : SheafOfModules.IsInvertible (projectiveLineProj k).presheaf (projectiveLineProj k).ringCatSheaf.2 H₁ :=
    Stacks.PicardUFD.isInvertible_twistingSheaf k 1 1
  have hP : topologicalKrullDim P = 2 := by
    simpa [P] using Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 3) (by decide)
  let l : MvPolynomial.homogeneousSubmodule (Fin 3) k 1 :=
    ⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X k 0⟩
  let I := Stacks.ProjectiveSpace.hyperplane l
  obtain ⟨e, ⟨el⟩, ew⟩ := Stacks.ProjectiveSpace.exists_iso_projectiveSpace_hyperplane (m := 1) l
    (MvPolynomial.X_ne_zero _)
  have eo : e.hom ≫ I.subschemeι ≫ s = p := by
    simpa only [s, p, Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
      Stacks.ProjectiveCohomology.toSpecZero_comp_Spec_map_ofHom_algebraMap] using ew
  have hd := topologicalKrullDim_projectiveLineProj k
  have hI : topologicalKrullDim I.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ e.inv.homeomorph.isHomeomorph).trans hd
  letI : Nonempty I.subscheme := ⟨e.hom (Classical.choice (inferInstance : Nonempty (projectiveLineProj k)))⟩
  letI : IsIntegral I.subscheme := isIntegral_of_isOpenImmersion e.inv
  obtain ⟨C,hC⟩ := exists_primeDivisor_of_integralCurve s hP (show MMP.Mori.IsCurveIn I from ⟨inferInstance,hI⟩)
  let M := (Scheme.Modules.pullback I.subschemeι).obj H
  letI : SheafOfModules.IsInvertible I.subscheme.presheaf I.subscheme.ringCatSheaf.2 M :=
    isInvertible_pullbackObj I.subschemeι H
  letI := isInvertible_pullbackObj e.hom M
  have lineIso : (Scheme.Modules.pullback e.hom).obj M ≅ H₁ := (Scheme.Modules.pullbackComp e.hom I.subschemeι).app H ≪≫ el
  have pullDegree :
      invertibleCurveDegree k (I.subschemeι ≫ s) hI.le M =
        invertibleCurveDegree k p hd.le ((Scheme.Modules.pullback e.hom).obj M) := by
    have aux (q : projectiveLineProj k ⟶ Spec (.of k)) [IsProper q] (hq : e.hom ≫ I.subschemeι ≫ s = q) :
        invertibleCurveDegree k (I.subschemeι ≫ s) hI.le M =
          invertibleCurveDegree k q hd.le ((Scheme.Modules.pullback e.hom).obj M) := by
      subst q
      unfold invertibleCurveDegree
      congr 1
      · exact finsum_congr fun n => by rw [finrank_cohomologyOverField_pullback k e.hom _ _ n]
      · exact finsum_congr fun n => by rw [finrank_cohomologyOverField_unit_pushforward k e.hom _ n]
    exact aux p eo
  have deg (J : P.IdealSheafData) (hJ : J = I) (dJ : topologicalKrullDim J.subscheme ≤ 1) :
      MMP.Mori.degreeOn k s J.subschemeι dJ H = 1 := by
    subst J
    exact pullDegree.trans ((invertibleCurveDegree_eq_of_iso k p hd.le lineIso).trans
      (invertibleCurveDegree_twistingSheaf_projectiveLineProj k 1))
  let D : MMP.Mori.Divisor P := Finsupp.single C 1
  let sm := (MMP.Mori.isSmoothScheme_iff s).2 (inferInstance : Smooth s)
  let hD := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm D
  letI := hD.isInvertibleModule_divisorialSheaf
  let G := Stacks.SheafOfModules.picardClass P.presheaf P.ringCatIsSheaf D.divisorialSheaf hD.isInvertibleModule_divisorialSheaf
  let T := Stacks.PicardUFD.twistPicardHom k 2
  have unitValue : surfacePicardForm s hP.le (T 1) G = 1 := by
    have dimC : topologicalKrullDim C.idealSheaf.subscheme ≤ 1 := by rw [hC]; exact hI.le
    exact (surfacePicardForm_comm s hP.le (T 1) G).trans
      ((surfacePicardForm_picardClass s hP.le D.divisorialSheaf H).trans
        ((surfacePair_prime_eq_degree s hP.le sm C (properCurveOfPrime s hP C) rfl hD H).trans
          ((properCurve_degree_eq_prime_degree s C (properCurveOfPrime s hP C) rfl dimC H).trans
            (deg _ hC dimC))))
  intro _ _ t L ht
  obtain ⟨m,hm⟩ := (Stacks.PicardUFD.twistPicardAddEquiv k 2 (by decide)).surjective L
  change T m = L at hm
  have value (a : ℤ) : T a = a • T 1 := by
    simpa only [smul_eq_mul, mul_one] using map_zsmul T a (1 : ℤ)
  have hm' : t ∣ m := by
    have hh := ht G
    change t ∣ surfacePicardForm s hP.le L G at hh
    simpa only [← hm, value m, map_zsmul, AddMonoidHom.zsmul_apply, smul_eq_mul, unitValue, mul_one] using hh
  obtain ⟨n,hn⟩ := hm'
  exact ⟨T n, by rw [← hm, hn, show t * n = t • n from rfl, map_zsmul]⟩

end DelPezzo
