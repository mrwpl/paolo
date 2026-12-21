import FanoThreefolds.NativeGenusTenConstructionCanonical
import FanoThreefolds.NativeGenusTenConstructionSuppliedGeometry
import FanoThreefolds.NativeGenusTenConstructionTarget

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
@[instance_reducible] private local instance tensor (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2
attribute [local instance] MvPolynomial.gradedAlgebra cutTwistInvertible cutBaseInvertible
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

theorem ambient_canonical_type (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    canonicalType (embedding k) 5 :=
  Adjacent.ambient_canonical

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (j : X ⟶ Plane k) [IsClosedImmersion j]

/-- All polarized invariants on the original smooth section of the split
adjoint fivefold by the two supplied linear forms. -/
theorem model (L : Fin 2 → Lin k) (ker : j.ker = sectionIdeal L)
    (sm : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim X = 3) :
    ModelConclusion (j ≫ projToSpecCoeff k 13) j := by
  obtain ⟨proj, integ, ⟨can⟩, sur⟩ := supplied_geometry_of_ambient_canonical j
    (ambient_canonical_type k) L ker sm dim
  letI := integ
  let s := j ≫ projToSpecCoeff k 13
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
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 13))
  have h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 (cutTwistInvertible j 1)
  obtain ⟨gen,rho⟩ := generator_and_number j dim sur h
  have cube := supplied_hyperplane_degree j L ker sm dim
  have vol : selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 18 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dim.le (fun _ => A) (fun _ => H)
      (fun _ => ⟨anti⟩)).trans cube
  have same := (X.picardClass_eq_iff A H ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA) h).2 ⟨anti⟩
  refine ⟨proj,sm,integ,dim,inferInstance,cutTwistInvertible j 1,hw,hA,⟨can⟩,⟨anti⟩,
    hyperplane_ample j,Scheme.Modules.isAmple_of_iso anti.symm (hyperplane_ample j),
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

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
