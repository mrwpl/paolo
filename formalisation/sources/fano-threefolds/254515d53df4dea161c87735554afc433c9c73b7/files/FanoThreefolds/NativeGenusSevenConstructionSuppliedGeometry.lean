import FanoThreefolds.NativeGenusSevenConstructionFlagPicard
import FanoThreefolds.NativeGenusSevenConstructionCanonical

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_comp_apply)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut (cutTwist)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Flag
noncomputable section
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (j : X ⟶ Plane k) [IsClosedImmersion j]

/-- The actual supplied source is identified over the original projective space
with the end of the flag. Pullback transports both differentials and Picard classes. -/
theorem supplied_geometry (L : Fin 7 → Lin k) (ker : j.ker = sectionIdeal L)
    (sm : Smooth (j ≫ projToSpecCoeff k 15)) (dim : topologicalKrullDim X = 3) :
    IsProjectiveVariety k (j ≫ projToSpecCoeff k 15) ∧ IsIntegral X ∧
    Nonempty (canonicalBundle (j ≫ projToSpecCoeff k 15) ≅ cutTwist j (-1)) ∧
    Function.Surjective (Spinor.twistHom j) := by
  obtain ⟨Y,i,ci,hi,flag⟩ := supplied_flag L j ker rfl sm dim.le
  letI : IsClosedImmersion i := ci
  have h : i.ker = j.ker := hi.trans ker.symm
  let m : X ⟶ Y := IsClosedImmersion.lift i j h.le
  letI : IsIso m := IsClosedImmersion.isIso_lift i j h
  let e : X ≅ Y := asIso m
  have tr : e.hom ≫ i = j := IsClosedImmersion.lift_fac i j h.le
  have nx : Nonempty X := not_isEmpty_iff.mp (fun h => by
    have b := (topologicalKrullDim_eq_bot_iff_isEmpty X).2 h
    rw [dim] at b
    exact WithBot.coe_ne_bot b)
  have ny : Nonempty Y := nx.map e.hom.base
  have gs := Spinor.ambient_smooth_dimension k
  have gi := Spinor.ambient_integral k
  have gk : canonicalType (Spinor.embedding k) 10 := Adjacent.ambient_canonical
  letI := flag.integral gs gi (by decide) ny
  letI : IsIntegral X := IsIntegral.of_isIso e.inv
  let q := i ≫ projToSpecCoeff k 15
  let p := j ≫ projToSpecCoeff k 15
  have overK : (e.hom ≫ i) ≫ projToSpecCoeff k 15 = p :=
    congrArg (fun f : X ⟶ Plane k => f ≫ projToSpecCoeff k 15) tr
  have sq : e.hom ≫ q = p ≫ 𝟙 _ :=
    (Category.assoc e.hom i (projToSpecCoeff k 15)).symm.trans (overK.trans (Category.comp_id p).symm)
  let g := Scheme.Hom.relativeDifferentialFormsMap e.hom q p (𝟙 _) sq 3
  letI : IsIso g := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale e.hom q p (𝟙 _) sq 3
  have eqv : canonicalBundle q ≅ cutTwist i (-1) := (flag.canonical gs gi gk (by decide) ny).some
  refine ⟨embedded_projective j,inferInstance,⟨(asIso g).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso eqv ≪≫
    (Scheme.Modules.pullbackComp e.hom i).app _ ≪≫ (Scheme.Modules.pullbackCongr tr).app _⟩,?_⟩
  intro z
  obtain ⟨a,ha⟩ := flag.picard gs gi gk (Spinor.ambient_twist_surjective k) (by decide) ny
    (pullbackPicardHom e.inv z)
  refine ⟨a,?_⟩
  change pullbackPicardHom j (Stacks.PicardUFD.twistPicardHom k 15 a) = z
  rw [←tr,pullbackPicardHom_comp_apply]
  change pullbackPicardHom e.hom (Spinor.twistHom i a) = z
  rw [ha,←pullbackPicardHom_comp_apply,e.hom_inv_id,Stacks.SheafOfModules.pullbackPicardHom_id]
  rfl

end
end FanoThreefolds.PanelE.GenusSeven.Flag
