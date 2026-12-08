import FanoThreefolds.PanelGQuadricCanonical
import FanoThreefolds.PanelGQuadricPicard
import FanoThreefolds.PanelGProjectiveSpaceNumbers
import FanoThreefolds.RecognitionGeometryImage
import FanoThreefolds.HyperplaneIntersection
import FanoThreefolds.CubicAdjunction
import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TopDegreeVanishing
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistCohomologyMonomial
import StacksFrontier.AlgebraicGeometry.ProperMapping
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.AdditivityUnconditional

open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf twistingSheafModule degreeSection
  isCoherent_twistingSheaf_polyGrading)
open Stacks.ProjectiveSpace.Cohomology

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

universe u
namespace FanoThreefolds.PanelG

@[instance_reducible] noncomputable local instance quadricDegreeModulesMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable (k : Type u) [Field k]

private noncomputable abbrev ambientEuler (a : ℤ) : ℤ :=
  @eulerCharacteristic k _ _ (projToSpecCoeff k 4) inferInstance
    (twistingSheafModule (polyGrading k 4) a) (isCoherent_twistingSheaf_polyGrading k 4 a)

/-- For twists of degree at least −4, the Euler characteristic on four-space is the
dimension of the degree-a polynomials for nonnegative a and zero otherwise. -/
private theorem ambientEuler_eq (a : ℤ) (ha : -4 ≤ a) :
    ambientEuler k a = if 0 ≤ a then (((5 + a.toNat - 1).choose a.toNat : ℕ) : ℤ) else 0 := by
  let p := projToSpecCoeff k 4
  let L := twistingSheafModule (polyGrading k 4) a
  letI : L.IsCoherent := isCoherent_twistingSheaf_polyGrading k 4 a
  have cmp (q : ℕ) : Module.finrank k (cohomologyOverField k p L q) =
      Module.finrank k (twistCohomology k 4 a q) :=
    (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 4 L q).toLinearEquiv.finrank_eq
  have vanish (q : ℕ) (hq : q ≠ 0) : Module.finrank k (twistCohomology k 4 a q) = 0 := by
    have hzero : Limits.IsZero (twistCohomology k 4 a q) := by
      by_cases h4 : q = 4
      · subst q
        exact isZero_twistCohomology_top_of_lt k 3 (by omega)
      · exact isZero_twistCohomology k 4 a q (by omega)
    letI := ModuleCat.subsingleton_of_isZero hzero
    exact Module.finrank_zero_of_subsingleton
  change eulerCharacteristic k p L = _
  rw [eulerCharacteristic_eq_finsum]
  simp only [cmp]
  rw [finsum_eq_single _ 0 (fun q hq => by simp [vanish q hq]), pow_zero, one_mul]
  split_ifs with h
  · rw [(twistCohomologyIsoHomogeneous k 4 a h).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
  · letI := ModuleCat.subsingleton_of_isZero (isZero_twistCohomology k 4 a 0 (by omega))
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

/-- The cube of the restricted hyperplane bundle on the given quadric zero scheme is two. -/
theorem quadricEquation_hyperplaneCube (F : polyGrading k 4 2) (hF : (F : MvPolynomial (Fin 5) k) ≠ 0)
    (hd : topologicalKrullDim (quadricThreefoldIdeal k F).subscheme = 3)
    [IsProper (quadricStructure k F)]
    [Stacks.Ample.IsInvertibleModule _ (restrictedTwist (quadricThreefoldIdeal k F).subschemeι 1)] :
    selfIntersectionNumber k (quadricStructure k F) (𝟙 _) 3 hd.le
      (restrictedTwist (quadricThreefoldIdeal k F).subschemeι 1) = 2 := by
  let J := quadricThreefoldIdeal k F
  let i := J.subschemeι
  let T (a : ℤ) := restrictedTwist i a
  letI (a : ℤ) : (T a).IsCoherent := embeddedTwist_coherent i a
  have eqn := selfIntersectionCube_eq_euler (quadricStructure k F) hd.le T (restrictedTwistZero i)
    (fun a => restrictedTwistProduct i a 1 (a + 1) rfl)
  change selfIntersectionNumber k (quadricStructure k F) (𝟙 _) 3 hd.le (T 1) =
    embeddedTwistEuler i 3 - 3 * embeddedTwistEuler i 2 + 3 * embeddedTwistEuler i 1 -
      embeddedTwistEuler i 0 at eqn
  have χ (a : ℤ) : embeddedTwistEuler i a = ambientEuler k a - ambientEuler k (a - 2) :=
    equationTwistEuler_sub F hF a
  rw [eqn, χ 3, χ 2, χ 1, χ 0]
  simp (disch := decide) only [ambientEuler_eq]
  decide

theorem smoothQuadricThreefold_proved : SmoothQuadricThreefoldStatement.{u} := by
  classical
  intro k _ _ _ X j _ F hF hJ hs
  let J := quadricThreefoldIdeal k F
  let i := J.subschemeι
  let p := projToSpecCoeff k 4
  let t := quadricStructure k F
  let s := j ≫ p
  obtain ⟨e, he⟩ := quadricPresentation j F hJ
  have triangle : e.hom ≫ i = j := he
  have structure_eq : e.hom ≫ t = s := by
    change e.hom ≫ i ≫ p = j ≫ p
    rw [← Category.assoc, triangle]
  have inverse : e.inv ≫ s = t := by rw [← structure_eq, e.inv_hom_id_assoc]
  have ht : Smooth t := by
    letI : Smooth s := hs
    rw [← inverse]
    infer_instance
  obtain ⟨projY, _, dimY⟩ := quadricEquation_geometry k F hF ht
  obtain ⟨projX, intX, dimX⟩ := threefoldGeometryOverIso e s t structure_eq projY dimY
  letI : IsIntegral X := intX
  letI : IsProper s := isProper_of_isProjectiveMorphism s projX.isProjective
  letI : IsProper t := isProper_of_isProjectiveMorphism t projY.isProjective
  obtain ⟨wY⟩ := quadricEquation_canonicalTwist k F hF ht
  let H := restrictedTwist j 1
  let W := canonicalBundle s
  let A := sheafDual W
  have sq : e.hom ≫ t = s ≫ 𝟙 _ := by simpa using structure_eq
  let g := Scheme.Hom.relativeDifferentialFormsMap e.hom t s (𝟙 _) sq 3
  letI : IsIso g := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale e.hom t s (𝟙 _) sq 3
  let wX := (asIso g).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso wY ≪≫ restrictedTwistOverIso e i j triangle (-3)
  letI hP : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 4))
      (twistingSheaf (polyGrading k 4) 1) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) 1
  letI hH : Stacks.Ample.IsInvertibleModule X H := isInvertible_pullbackObj j _
  letI : IsProjectiveVariety k s := projX
  letI : Smooth s := hs
  letI : MMP.Mori.IsVariety k s := projX.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dimX
  letI hw : Stacks.Ample.IsInvertibleModule X W := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI iw : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hw
  letI ia : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A :=
    Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf X.presheaf X.ringCatSheaf.2 W
  letI hA : Stacks.Ample.IsInvertibleModule X A := ia.toAlgebraicGeometry
  have h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hH
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let O1 : P.Modules := twistingSheaf (polyGrading k 4) 1
  have ampP := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P O1).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 4)
  have ampH := Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion j O1 ampP
  have ample := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ampH
  let comparison := quadricAnticanonicalPower j wX
  have coeff : X.picardClass A ia = (3 : ℤ) • X.picardClass H h :=
    ((X.picardClass_eq_iff _ _ _ _).2 ⟨comparison⟩).trans (PanelB.DegreeBound.amplePower_picardClass H 3)
  have ampA := Scheme.Modules.isAmple_of_iso comparison.symm
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).2
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 3 (by decide) ample))
  letI : Stacks.Ample.IsInvertibleModule J.subscheme (restrictedTwist i 1) :=
    isInvertible_pullbackObj i O1
  have cube : selfIntersectionNumber k s (𝟙 X) 3 dimX.le H = 2 :=
    (hyperplaneCubeOverIso e i j triangle dimX dimY).trans
      (quadricEquation_hyperplaneCube k F hF dimY)
  have volume := cube_of_picardClass_eq_zsmul s dimX.le A H 3 coeff
  rw [cube] at volume
  have onto := (surjective_restrictedHyperplane_iff_surjective_pullbackPicardHom j h).2
    (surjective_pullbackPicardHom_quadric j F hF hJ)
  have gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) := by
    refine ⟨?_, onto⟩
    let c := X.picardClass H h
    let B := picardIntersection k s (𝟙 X) 3 dimX.le
    let f := B.toLinearMap (fun _ => c) 0
    have evalH : B (fun _ => c) = 2 :=
      (picardIntersection_picardClass k s (𝟙 X) 3 dimX.le (fun _ => H)).trans cube
    have hf : f c = 2 := by
      simpa [f, MultilinearMap.toLinearMap_apply, Function.update_eq_self] using evalH
    intro a b hab
    change a • c = b • c at hab
    have eq : a * 2 = b * 2 := by simpa [map_zsmul, hf, zsmul_eq_mul] using congrArg f hab
    omega
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s dimX
  refine ⟨projX, hs, inferInstanceAs (IsIntegral X), dimX,
    inferInstanceAs (IsProper s), hH, hw, hA, ⟨wX⟩, ampH, ampA,
    cube, volume, h, gen, picardNumber_one_of_ample_picardGenerator s H C ampH gen.surjective,
    (tensorPowerIso_iff_picardClass_eq_zsmul A H ia h 3).2 coeff, ?_⟩
  intro r _ L i root
  obtain ⟨m, hm⟩ := gen.surjective (X.picardClass L i)
  have eqn := (tensorPowerIso_iff_picardClass_eq_zsmul A L ia i r).1 root
  apply Int.le_of_dvd (by decide : (0 : ℤ) < 3)
  refine ⟨m, gen.injective ?_⟩
  change (3 : ℤ) • X.picardClass H h = (r * m) • X.picardClass H h
  change m • X.picardClass H h = _ at hm
  rw [mul_zsmul, hm, ← eqn, coeff]

end FanoThreefolds.PanelG
