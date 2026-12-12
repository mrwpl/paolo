import FanoThreefolds.NativeGenusSevenConstructionSuppliedGeometry
import FanoThreefolds.NativeGenusSevenConstructionTarget
import FanoThreefolds.CubicNumericalPicard
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusSeven
noncomputable section
@[instance_reducible] private local instance tensor (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2
attribute [local instance] MvPolynomial.gradedAlgebra cutTwistInvertible cutBaseInvertible
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (j : X ⟶ Flag.Plane k) [IsClosedImmersion j]

private theorem generator_and_number [IsIntegral X] (hd : topologicalKrullDim X = 3)
    (gen : Function.Surjective (Spinor.twistHom j))
    (inv : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (cutTwist j 1)) :
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass (cutTwist j 1) inv)) ∧
      MMP.Mori.picardNumber (j ≫ projToSpecCoeff k 15) = 1 := by
  let s := j ≫ projToSpecCoeff k 15
  let H := cutTwist j 1
  let h := X.picardClass H inv
  have surj : Function.Surjective (zmultiplesHom X.picardGroup h) := by
    intro z
    obtain ⟨n,hn⟩ := gen z
    refine ⟨n,?_⟩
    change n • h = z
    rw [← show Spinor.twistHom j 1 = h from Spinor.twistHom_apply j 1]
    exact (DFunLike.congr_fun ((zmultiplesHom X.picardGroup).apply_symm_apply (Spinor.twistHom j)) n).trans hn
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s hd
  let B := picardIntersection k s C.ι 1 C.dim_le
  let f := B.toLinearMap (fun _ => h) 0
  have val : B (fun _ => h) = C.degree k H :=
    (picardIntersection_picardClass k s C.ι 1 C.dim_le (fun _ => H)).trans
      (intersectionNumber_one_eq_invertibleCurveDegree k s C.ι C.dim_le H)
  have pos : 0 < f h := by
    simpa [f,MultilinearMap.toLinearMap_apply,Function.update_eq_self,val] using
      properCurve_degree_pos_of_ample s H C (Flag.hyperplane_ample j)
  refine ⟨⟨?_,surj⟩,picardNumber_one_of_ample_picardGenerator s H C (Flag.hyperplane_ample j) surj⟩
  intro n m eq
  change n • h = m • h at eq
  apply mul_right_cancel₀ pos.ne'
  simpa [map_zsmul,zsmul_eq_mul] using congrArg f eq

/-- A supplied smooth expected-dimensional linear section of the split spinor
tenfold has its original half-spin hyperplane as primitive anticanonical bundle. -/
theorem model (L : Fin 7 → Flag.Lin k) (ker : j.ker = sectionIdeal L)
    (sm : Smooth (j ≫ projToSpecCoeff k 15)) (dim : topologicalKrullDim X = 3) :
    ModelConclusion j := by
  obtain ⟨proj,integ,⟨can⟩,sur⟩ := Flag.supplied_geometry j L ker sm dim
  letI := integ
  let s := j ≫ projToSpecCoeff k 15
  let H := cutTwist j 1
  let W := canonicalBundle s
  let A := sheafDual W
  let prod : W ⊗ H ≅ 𝟙_ X.Modules := whiskerRightIso can H ≪≫
    cutTwistProduct j (-1) 1 0 (by decide) ≪≫ cutTwistUnit j
  let anti : A ≅ H := (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    X.presheaf X.ringCatSheaf.2 W H prod).symm
  letI (a : ℤ) : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (cutTwist j a) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (cutTwistInvertible j a)
  letI hw := (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.2 can.symm).toAlgebraicGeometry
  letI hA := (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.2 anti.symm).toAlgebraicGeometry
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 15))
  have h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 (cutTwistInvertible j 1)
  obtain ⟨gen,rho⟩ := generator_and_number j dim sur h
  have cube := Flag.supplied_hyperplane_degree j L ker sm dim
  have vol : selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 12 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dim.le (fun _ => A) (fun _ => H)
      (fun _ => ⟨anti⟩)).trans cube
  have same := (X.picardClass_eq_iff A H ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA) h).2 ⟨anti⟩
  refine ⟨proj,sm,integ,dim,inferInstance,cutTwistInvertible j 1,hw,hA,⟨can⟩,⟨anti⟩,
    Flag.hyperplane_ample j,Scheme.Modules.isAmple_of_iso anti.symm (Flag.hyperplane_ample j),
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
    rw [one_zsmul,mul_zsmul,hm,←root,same]

theorem genusSevenConstructionStatement_proved : GenusSevenConstructionStatement.{u} := by
  intro k _ _ _ X j _ L _ ker sm dim
  exact model j L ker sm dim

end
end FanoThreefolds.PanelE.GenusSeven
