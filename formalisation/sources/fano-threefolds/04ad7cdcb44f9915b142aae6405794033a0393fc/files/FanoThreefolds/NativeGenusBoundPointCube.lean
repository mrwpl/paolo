import FanoThreefolds.NativeGenusBoundPointRestriction
import FanoThreefolds.NativeGenusBoundBirationalCube
import FanoThreefolds.NativeGenusBoundBlowupProducts
import FanoThreefolds.PanelGProjectiveSpaceGeometry
import FanoThreefolds.PanelGRegularCutNumerics
import DelPezzo.BlowupCriterionPlanePairing

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance pointCubeTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem plane_surface (k : Type u) [Field k] :
    DelPezzo.IsSmoothProjectiveIntegralSurface (projToSpecCoeff k 2) := by
  let S := Spec (.of k)
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let p := projToSpecCoeff k 2
  let e := (polynomialComparison k 2).iso
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 2
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 2
  letI : IsVariety k p := {}
  have tri : e.hom ≫ p = (projectiveSpaceOver 2 S ↘ S) := (polynomialComparison k 2).toBase
  have variety := (isProjectiveVariety_iff k p).2 ⟨inferInstance,
    ⟨2,e.inv,inferInstance,(congrArg (e.inv ≫ ·) tri.symm).trans (e.inv_hom_id_assoc p)⟩⟩
  exact ⟨variety,Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 2,
    PanelG.RegularCut.polynomialProj_dimension k 2⟩

theorem plane_square (k : Type u) [Field k] :
    let B := DelPezzo.CubicPicard.form (projToSpecCoeff k 2) (plane_surface k)
    B (planeTwistClass k 1) (planeTwistClass k 1) = 1 := by
  let L := twistingSheaf (polyGrading k 2) 1
  let d := (plane_surface k).2.2.le
  exact (DelPezzo.surfacePicardForm_picardClass (projToSpecCoeff k 2) d L L).trans
    ((DelPezzo.planeTwistPair k d 1 1).trans (one_mul _))

/-- The tensor comparison used for the tangent system identifies its
integral Picard class with the pullback minus twice the divisor. -/
theorem residual_class (f : X ⟶ Y) (E : X.IdealSheafData) [cart : IsEffectiveCartierDivisor E]
    (H : Y.Modules) [invH : Stacks.Ample.IsInvertibleModule Y H]
    (M : X.Modules) [invM : Stacks.Ample.IsInvertibleModule X M]
    (e : M ⊗ divisorSheaf (E^2) ≅ (Scheme.Modules.pullback f).obj H) :
    X.picardClass M invM = schemePullbackClassHom f (Y.picardClass H invH) -
      (2 : ℤ) • picardClass E := by
  let P := (Scheme.Modules.pullback f).obj H
  let D := divisorSheaf (E^2)
  letI eff := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  let iD := Stacks.Divisors.isInvertible_invertibleSheaf_picard (E^2)
  letI := isInvertible_pullbackObj f H
  have p := DelPezzo.CubicPicard.pullbackClass_of_iso f H P invH inferInstance (Iso.refl _)
  have h : X.picardClass M invM + picardClass (E^2) =
      schemePullbackClassHom f (Y.picardClass H invH) :=
    (Stacks.SheafOfModules.picardClass_schemeTensor X M D invM iD).symm.trans
      (((X.picardClass_eq_iff _ _ _ _).2 ⟨e⟩).trans p.symm)
  have h₂ : picardClass (E^2) = (2 : ℤ) • picardClass E :=
    Stacks.Divisors.picardClass_pow E 2
  rw [h₂] at h
  exact eq_sub_of_add_eq h

set_option maxHeartbeats 600000 in
/-- On the original-field point blowup the pullback has zero restriction
to the exceptional plane and the tangent class restricts to a conic. -/
theorem tangent_cube [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (dim : topologicalKrullDim Y = 3) (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p]
    (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥) (d : topologicalKrullDim (blowUp p.ker) = 3)
    (a : Y.picardGroup) :
    let f := blowUpToBase p.ker
    let B := schemePullbackClassHom f a
    let E := picardClass (exceptionalIdeal p.ker)
    cube (f ≫ s) d (B - (2 : ℤ) • E) = cube s dim a - 8 := by
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  let q := f ≫ s
  let B := schemePullbackClassHom f a
  let A := B - (2 : ℤ) • picardClass E
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase p.ker ≫ s))
  have bir : IsBirational f := isBirational_blowUpToBase p.ker nz
  letI : IsDominant f := bir.isDominant
  have vol : cube q d B = cube s dim a := by
    have h := cube_pullback s f d dim a
    rw [(degree_one_iff_isBirational f).mpr bir,Nat.cast_one,one_mul] at h
    exact h
  obtain ⟨e,w,⟨twist⟩⟩ := exceptional_plane s p hp
  let j := e.hom ≫ E.subschemeι
  let r := schemePullbackClassHom j
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (e.hom ≫ E.subschemeι))
  have tri : j ≫ f = projToSpecCoeff k 2 ≫ p := (Category.assoc _ _ _).trans w
  have face : j ≫ q = projToSpecCoeff k 2 := by
    unfold q
    rw [← Category.assoc,tri,Category.assoc,hp,Category.comp_id]
  have ker : j.ker = E := (Scheme.Hom.ker_comp_of_isIso e.hom E.subschemeι).trans E.ker_subschemeι
  obtain ⟨triv,neg⟩ := plane_classes p j tri twist a
  let L := planeTwistClass k 1
  have rb : r B = 0 := triv
  have re : r (picardClass E) = -L := neg
  have ra : r A = (2 : ℤ) • L := by
    unfold A
    rw [map_sub,map_zsmul,rb,re,smul_neg,zero_sub,neg_neg]
  let P := picardIntersection k q (𝟙 _) 3 d.le
  let Q := DelPezzo.CubicPicard.form (projToSpecCoeff k 2) (plane_surface k)
  have pair (x y : (blowUp p.ker).picardGroup) : P ![picardClass E,x,y] = Q (r x) (r y) :=
    Section.cartier_pair q d _ (plane_surface k) j face E ker x y
  have aa : P ![picardClass E,A,A] = 4 := by
    have h : Q L L = 1 := plane_square k
    rw [pair,ra,map_zsmul Q,AddMonoidHom.zsmul_apply,map_zsmul (Q L),h]
    decide
  have ab : P ![picardClass E,A,B] = 0 := by rw [pair,rb,map_zero]
  have bb : P ![picardClass E,B,B] = 0 := by rw [pair,rb,map_zero (Q 0)]
  change cube q d A = cube s dim a - 8
  have delta : cube q d A = cube q d B - 2 *
      (P ![picardClass E,A,A] + P ![picardClass E,A,B] + P ![picardClass E,B,B]) :=
    cube_decrement q d A B (picardClass E) (sub_add_cancel _ _)
  rw [delta,aa,ab,bb,vol]
  ring

end FanoThreefolds.PanelE.GenusBound.Point
