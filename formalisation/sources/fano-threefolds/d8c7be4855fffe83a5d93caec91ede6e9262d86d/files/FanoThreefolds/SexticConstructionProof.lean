import FanoThreefolds.PanelBRemainingProposals
import FanoThreefolds.SexticConstructionCharts
import FanoThreefolds.SexticConstructionGeometry
import FanoThreefolds.SexticConstructionCanonical
import FanoThreefolds.SexticConstructionPicard
import FanoThreefolds.SexticConstructionNumbers
import FanoThreefolds.APIWeightedSexticSuppliedTarget
import FanoThreefolds.PanelBAmbientAlgebra

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.SheafOfModules (schemeTensor isInvertible_schemeTensor picardClass_schemeTensor)

namespace FanoThreefolds.PanelB.DegreeOne
universe u

@[instance_reducible] noncomputable local instance suppliedMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

theorem suppliedWeightedSexticStatement_proved : SuppliedWeightedSexticStatement.{u} := by
  classical
  intro k _ _ _ F h
  let X := F.model
  let s := F.toSpec
  let H := F.twist 1
  let w := canonicalBundle s
  let A := sheafDual w
  have hd := F.model_dimension h
  letI hp : IsProper s := F.isProper_toSpec
  letI var : IsProjectiveVariety k s := F.projectiveVariety h
  letI intX : IsIntegral X := F.model_isIntegral h
  letI smooth : Smooth s := h.2.2
  letI : MMP.Mori.IsVariety k s := var.toIsVariety
  letI : SmoothOfRelativeDimension 3 s :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI hH : Stacks.Ample.IsInvertibleModule X H := F.invertible_twist h 1
  letI hw : Stacks.Ample.IsInvertibleModule X w := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI := Stacks.RelativeVeryAmple.stacksIsInvertible X w
  letI hA : Stacks.Ample.IsInvertibleModule X A :=
    (Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf X.presheaf X.ringCatSheaf.2 w).toAlgebraicGeometry
  obtain ⟨can⟩ := F.canonicalTwist h
  let cancel : w ⊗ F.twist 2 ≅ 𝟙_ X.Modules :=
    whiskerRightIso can _ ≪≫ F.twistProduct h (-2) 2 ≪≫
      (F.twistPowerIso h 0).symm ≪≫ Stacks.Ample.tensorPowModuleZeroIso X H
  let dual : F.twist 2 ≅ A := Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    X.presheaf X.ringCatSheaf.2 w (F.twist 2) cancel
  let square : A ≅ H ⊗ H := dual.symm ≪≫ (F.twistProduct h 1 1).symm
  letI : Stacks.Ample.IsInvertibleModule X (F.twist 2) := F.invertible_twist h 2
  have ampleA : Scheme.Modules.IsAmple X A := Scheme.Modules.isAmple_of_iso dual (F.ample_twist_two h)
  have degree := (F.degree_and_euler h).1
  let iH := Stacks.RelativeVeryAmple.stacksIsInvertible X H
  let iA := Stacks.RelativeVeryAmple.stacksIsInvertible X A
  have twice : X.picardClass A iA = (2 : ℤ) • X.picardClass H iH := calc
    _ = X.picardClass (schemeTensor X H H) (isInvertible_schemeTensor X H H iH iH) :=
      (X.picardClass_eq_iff _ _ _ _).2 ⟨square⟩
    _ = _ := (picardClass_schemeTensor X H H iH iH).trans (two_zsmul _).symm
  have volume : selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 8 := by
    rw [cube_of_picardClass_eq_zsmul s hd.le A H 2 twice, degree] <;> decide
  letI : IsAddCyclic X.picardGroup := F.modelPicardCyclic h ampleA
  obtain ⟨g, gen⟩ := IsAddCyclic.exists_zsmul_surjective (G := X.picardGroup)
  let c := X.picardClass H iH
  let B := picardIntersection k s (𝟙 X) 3 hd.le
  let f := B.toLinearMap (fun _ => c) 0
  have eval : B (fun _ => c) = 1 :=
    (picardIntersection_picardClass k s (𝟙 X) 3 hd.le (fun _ => H)).trans degree
  have one : f c = 1 := by simpa [f, MultilinearMap.toLinearMap_apply, Function.update_eq_self] using eval
  have bij := (cyclic_polarization_detected_by_one g c gen f.toAddMonoidHom one).1
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s hd
  have rho := picardNumber_one_of_ample_picardGenerator s H C (F.ample_twist_one h) bij.2
  refine ⟨var, smooth, intX, hd, hp, hH, hw, hA, ⟨can⟩, ⟨square⟩, F.ample_twist_one h,
    ampleA, degree, volume, iH, bij, rho, (tensorPowerIso_iff_picardClass_eq_zsmul A H iA iH 2).2 twice, ?_⟩
  intro r hr L i root
  obtain ⟨a, ha⟩ := bij.2 (X.picardClass L i)
  have rel := (tensorPowerIso_iff_picardClass_eq_zsmul A L iA i r).1 root
  change a • c = X.picardClass L i at ha
  have eq : (2 : ℤ) • c = (r * a) • c := twice.symm.trans (by rw [rel, ← ha, mul_zsmul])
  have div : r ∣ (2 : ℤ) := ⟨a, bij.1 (show zmultiplesHom _ c 2 = zmultiplesHom _ c (r*a) from eq)⟩
  exact Int.le_of_dvd (by decide) div
end FanoThreefolds.PanelB.DegreeOne
