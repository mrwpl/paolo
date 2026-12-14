import FanoThreefolds.NativeGenusTenConstructionFlagPicard
import FanoThreefolds.CubicNumericalPicard
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_comp_apply)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  MvPolynomial.gradedAlgebra cutTwistInvertible cutBaseInvertible
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (j : X ⟶ Plane k) [IsClosedImmersion j]

/-- The actual supplied source is identified over the original projective space
with the end of the flag. Pullback transports both differentials and Picard classes. -/
theorem supplied_geometry_of_ambient_canonical (gk : canonicalType (embedding k) 5)
    (L : Fin 2 → Lin k) (ker : j.ker = sectionIdeal L)
    (sm : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim X = 3) :
    IsProjectiveVariety k (j ≫ projToSpecCoeff k 13) ∧ IsIntegral X ∧
    Nonempty (canonicalBundle (j ≫ projToSpecCoeff k 13) ≅ cutTwist j (-1)) ∧
    Function.Surjective (twistHom j) := by
  obtain ⟨Y, i, e, ci, flag, tr⟩ := section_flag_iso j L ker (d := 3) rfl sm dim.le
  letI : IsClosedImmersion i := ci
  have nx : Nonempty X := not_isEmpty_iff.mp (fun h => by
    have b := (topologicalKrullDim_eq_bot_iff_isEmpty X).2 h
    rw [dim] at b
    exact WithBot.coe_ne_bot b)
  have ny : Nonempty Y := nx.map e.hom.base
  have gs := ambient_smooth_dimension k
  have gi := ambient_integral k
  letI := flag.integral gs gi (by decide) ny
  letI : IsIntegral X := IsIntegral.of_isIso e.inv
  let q := i ≫ projToSpecCoeff k 13
  let p := j ≫ projToSpecCoeff k 13
  have overK : (e.hom ≫ i) ≫ projToSpecCoeff k 13 = p :=
    congrArg (fun f : X ⟶ Plane k => f ≫ projToSpecCoeff k 13) tr
  have sq : e.hom ≫ q = p ≫ 𝟙 _ :=
    (Category.assoc e.hom i (projToSpecCoeff k 13)).symm.trans (overK.trans (Category.comp_id p).symm)
  let g := Scheme.Hom.relativeDifferentialFormsMap e.hom q p (𝟙 _) sq 3
  letI : IsIso g := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale e.hom q p (𝟙 _) sq 3
  have eqv : canonicalBundle q ≅ cutTwist i (-1) := (flag.canonical gs gi gk (by decide) ny).some
  refine ⟨embedded_projective j,inferInstance,⟨(asIso g).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso eqv ≪≫
    (Scheme.Modules.pullbackComp e.hom i).app _ ≪≫ (Scheme.Modules.pullbackCongr tr).app _⟩,?_⟩
  intro z
  obtain ⟨a,ha⟩ := flag.picard gs gi gk (ambient_twist_surjective k) (by decide) ny
    (pullbackPicardHom e.inv z)
  refine ⟨a,?_⟩
  change pullbackPicardHom j (Stacks.PicardUFD.twistPicardHom k 13 a) = z
  rw [←tr,pullbackPicardHom_comp_apply]
  change pullbackPicardHom e.hom (twistHom i a) = z
  rw [ha,←pullbackPicardHom_comp_apply,e.hom_inv_id,Stacks.SheafOfModules.pullbackPicardHom_id]
  rfl

/-- Positivity of the hyperplane class on a proper curve excludes torsion of
the generator and identifies the numerical Picard rank. -/
theorem generator_and_number [IsIntegral X] (hd : topologicalKrullDim X = 3)
    (gen : Function.Surjective (twistHom j))
    (inv : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (cutTwist j 1)) :
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass (cutTwist j 1) inv)) ∧
      MMP.Mori.picardNumber (j ≫ projToSpecCoeff k 13) = 1 := by
  let s := j ≫ projToSpecCoeff k 13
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

theorem supplied_picard_of_ambient_canonical (gk : canonicalType (embedding k) 5)
    (L : Fin 2 → Lin k) (ker : j.ker = sectionIdeal L)
    (sm : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim X = 3)
    (inv : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (cutTwist j 1)) :
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass (cutTwist j 1) inv)) ∧
      MMP.Mori.picardNumber (j ≫ projToSpecCoeff k 13) = 1 := by
  obtain ⟨_, integ, _, gen⟩ := supplied_geometry_of_ambient_canonical j gk L ker sm dim
  letI := integ
  exact generator_and_number j dim gen inv

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
