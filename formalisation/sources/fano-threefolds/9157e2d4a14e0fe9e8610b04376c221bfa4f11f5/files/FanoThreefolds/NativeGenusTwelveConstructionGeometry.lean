import FanoThreefolds.NativeGenusTwelveConstructionTarget
import FanoThreefolds.NativeGenusTenConstructionPicard
import FanoThreefolds.CubicNumericalPicard
import FanoThreefolds.PanelGRegularCutAdjunction
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleDualEvaluation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open FanoThreefolds.PanelG.RegularCut
open FanoThreefolds.PanelE.GenusTen.Adjoint (twistHom twistHom_apply)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve
noncomputable section
@[instance_reducible] private local instance tensor (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2
attribute [local instance] MvPolynomial.gradedAlgebra cutTwistInvertible cutBaseInvertible
  FanoThreefolds.recognitionDivisorInvertible Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] {X : Scheme.{u}} (j : X ⟶ Plane k) [IsClosedImmersion j]

theorem suppliedIdentification_of_kernel (s : X ⟶ Spec (.of k)) (B : Net k)
    (overField : j ≫ projToSpecCoeff k orderedDimension = s) (hk : j.ker = sectionIdeal B) :
    SuppliedIdentification s j B := by
  let I := sectionIdeal B
  have same : I.subschemeι.ker = j.ker := I.ker_subschemeι.trans hk.symm
  let f := IsClosedImmersion.lift I.subschemeι j same.le
  letI : IsIso f := IsClosedImmersion.isIso_lift I.subschemeι j same
  let e : X ≅ I.subscheme := asIso f
  have tr : e.hom ≫ I.subschemeι = j := IsClosedImmersion.lift_fac I.subschemeι j same.le
  refine ⟨e,tr,?_,?_⟩
  · rw [← Category.assoc,tr,overField]
  · let T := twistingSheaf (polyGrading k orderedDimension) (1 : ℤ)
    exact ⟨(Scheme.Modules.pullbackComp e.hom I.subschemeι).app T ≪≫
      (Scheme.Modules.pullbackCongr tr).app T⟩

theorem embedded_projective [IsIntegral X] :
    IsProjectiveVariety k (j ≫ projToSpecCoeff k orderedDimension) := by
  let f := projToSpecCoeff k orderedDimension
  letI : IsProper f := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k _
  letI : IsVariety k (j ≫ f) := {}
  let b := (polynomialComparison k orderedDimension).iso
  have hb : b.hom ≫ f = (projectiveSpaceOver orderedDimension (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k orderedDimension).toBase
  exact (isProjectiveVariety_iff k (j ≫ f)).2 ⟨inferInstance,⟨orderedDimension,j ≫ b.inv,inferInstance,
    by rw [Category.assoc,← hb,b.inv_hom_id_assoc]⟩⟩

theorem hyperplane_ample : Scheme.Modules.IsAmple X (cutTwist j 1) :=
  isAmple_pullback_of_isFinite j _ ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k orderedDimension))

def anti_of_canonical {s : X ⟶ Spec (.of k)} (can : canonicalBundle s ≅ cutTwist j (-1)) :
    sheafDual (canonicalBundle s) ≅ cutTwist j 1 :=
  let prod : canonicalBundle s ⊗ cutTwist j 1 ≅ 𝟙_ X.Modules :=
    whiskerRightIso can (cutTwist j 1) ≪≫ cutTwistProduct j (-1) 1 0 (by decide) ≪≫ cutTwistUnit j
  (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    X.presheaf X.ringCatSheaf.2 (canonicalBundle s) (cutTwist j 1) prod).symm

variable [IsAlgClosed k] [CharZero k] [IsIntegral X]

theorem generator_and_number (hd : topologicalKrullDim X = 3)
    (gen : Function.Surjective (twistHom j))
    (inv : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (cutTwist j 1)) :
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass (cutTwist j 1) inv)) ∧
      MMP.Mori.picardNumber (j ≫ projToSpecCoeff k orderedDimension) = 1 := by
  let s := j ≫ projToSpecCoeff k orderedDimension
  let H := cutTwist j 1
  let h := X.picardClass H inv
  have surj : Function.Surjective (zmultiplesHom X.picardGroup h) := by
    intro z
    obtain ⟨n,hn⟩ := gen z
    refine ⟨n,?_⟩
    change n • h = z
    rw [← show twistHom j 1 = h from twistHom_apply j 1]
    exact (DFunLike.congr_fun ((zmultiplesHom X.picardGroup).apply_symm_apply (twistHom j)) n).trans hn
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s hd
  let B := picardIntersection k s C.ι 1 C.dim_le
  let f := B.toLinearMap (fun _ => h) 0
  have val : B (fun _ => h) = C.degree k H :=
    (picardIntersection_picardClass k s C.ι 1 C.dim_le (fun _ => H)).trans
      (intersectionNumber_one_eq_invertibleCurveDegree k s C.ι C.dim_le H)
  have pos : 0 < f h := by
    simpa [f,MultilinearMap.toLinearMap_apply,Function.update_eq_self,val] using
      properCurve_degree_pos_of_ample s H C (hyperplane_ample j)
  refine ⟨⟨?_,surj⟩,picardNumber_one_of_ample_picardGenerator s H C (hyperplane_ample j) surj⟩
  intro n m eq
  change n • h = m • h at eq
  apply mul_right_cancel₀ pos.ne'
  simpa [map_zsmul,zsmul_eq_mul] using congrArg f eq

/-- Assemble the intrinsic conclusion from the canonical comparison, integral
Picard generation, and the cube on the actual embedded scheme. -/
theorem model_of_geometry (sm : Smooth (j ≫ projToSpecCoeff k orderedDimension))
    (dim : topologicalKrullDim X = 3)
    (can : canonicalBundle (j ≫ projToSpecCoeff k orderedDimension) ≅ cutTwist j (-1))
    (sur : Function.Surjective (twistHom j))
    (cube : selfIntersectionNumber k (j ≫ projToSpecCoeff k orderedDimension) (𝟙 X) 3 dim.le
      (cutTwist j 1) = 22) : ModelConclusion (j ≫ projToSpecCoeff k orderedDimension) j := by
  let s := j ≫ projToSpecCoeff k orderedDimension
  let H := cutTwist j 1
  let W := canonicalBundle s
  let A := sheafDual W
  let anti : A ≅ H := anti_of_canonical j can
  letI (a : ℤ) : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (cutTwist j a) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (cutTwistInvertible j a)
  letI hw := (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.2 can.symm).toAlgebraicGeometry
  letI hA := (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.2 anti.symm).toAlgebraicGeometry
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k orderedDimension))
  have h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 (cutTwistInvertible j 1)
  obtain ⟨gen,rho⟩ := generator_and_number j dim sur h
  have vol : selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 22 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dim.le (fun _ => A) (fun _ => H)
      (fun _ => ⟨anti⟩)).trans cube
  have same := (X.picardClass_eq_iff A H
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA) h).2 ⟨anti⟩
  refine ⟨embedded_projective j,sm,inferInstance,dim,inferInstance,cutTwistInvertible j 1,
    hw,hA,⟨can⟩,⟨anti⟩,hyperplane_ample j,Scheme.Modules.isAmple_of_iso anti.symm (hyperplane_ample j),
    cube,vol,?_,h,gen,rho,?_⟩
  · intro g
    rw [vol]
    omega
  · refine ⟨⟨by decide,X.picardClass H h,same.trans (one_zsmul _).symm⟩,?_⟩
    rintro n ⟨_,c,root⟩
    obtain ⟨m,hm⟩ := gen.2 c
    change m • X.picardClass H h = c at hm
    apply Int.le_of_dvd (by decide : 0 < (1:ℤ))
    refine ⟨m,gen.1 ?_⟩
    change (1:ℤ) • X.picardClass H h = (n*m) • X.picardClass H h
    rw [one_zsmul,mul_zsmul,hm,← root,same]

end
end FanoThreefolds.PanelE.GenusTwelve
