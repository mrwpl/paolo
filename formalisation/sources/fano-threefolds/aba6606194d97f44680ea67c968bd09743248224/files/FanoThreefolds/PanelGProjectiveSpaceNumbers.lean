import FanoThreefolds.PanelGProjectiveSpaceCanonical
import FanoThreefolds.PanelGProjectiveSpacePicard
import FanoThreefolds.PanelGIndexBoundVanishing

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelG

theorem projectiveThreeSpaceInvariants_proved : ProjectiveThreeSpaceInvariantsStatement.{u} := by
  intro k _ _ _
  let P := DoubleSolidBase k
  let s := projToSpecCoeff k 3
  let H := doubleSolidTwist k 1
  let W := canonicalBundle s
  let A := sheafDual W
  letI : SmoothOfRelativeDimension 3 s :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 3
  letI : Smooth s := SmoothOfRelativeDimension.smooth (n := 3) s
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : IsProper s := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  letI hH : Stacks.Ample.IsInvertibleModule P H := doubleSolidTwistInvertible k 1
  letI hw : Stacks.Ample.IsInvertibleModule P W := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI iw : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hw
  letI ia : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 A :=
    Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf P.presheaf P.ringCatSheaf.2 W
  letI hA : Stacks.Ample.IsInvertibleModule P A := ia.toAlgebraicGeometry
  have h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hH
  let hd := projectiveThreeSpaceDimension k
  let ample := Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 3
  have ampH : Scheme.Modules.IsAmple P H := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P H).2 ample
  let comparison := projectiveThreeSpaceAnticanonicalPower k
  have coeff : P.picardClass A ia = (4 : ℤ) • P.picardClass H h :=
    ((P.picardClass_eq_iff _ _ _ _).2 ⟨comparison⟩).trans (PanelB.DegreeBound.amplePower_picardClass H 4)
  have ampA := Scheme.Modules.isAmple_of_iso comparison.symm
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 4 (by decide) ample))
  have cube := doubleSolidBase_hyperplaneCube k hd
  have volume := cube_of_picardClass_eq_zsmul s hd.le A H 4 coeff
  rw [cube] at volume
  have gen := projectiveThreeSpacePicard k h
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s hd
  refine ⟨projectiveThreeSpaceVariety k, inferInstanceAs (Smooth s), inferInstanceAs (IsIntegral P), hd,
    inferInstanceAs (IsProper s), hH, hw, hA, ⟨projectiveThreeSpaceCanonicalIso k⟩, ampH, ampA,
    cube, volume, h, gen, picardNumber_one_of_ample_picardGenerator s H C ampH gen.surjective,
    (tensorPowerIso_iff_picardClass_eq_zsmul A H ia h 4).2 coeff, ?_⟩
  intro r _ L i root
  obtain ⟨m, hm⟩ := gen.surjective (P.picardClass L i)
  have eqn := (tensorPowerIso_iff_picardClass_eq_zsmul A L ia i r).1 root
  apply Int.le_of_dvd (by decide : (0 : ℤ) < 4)
  refine ⟨m, gen.injective ?_⟩
  change (4 : ℤ) • P.picardClass H h = (r * m) • P.picardClass H h
  change m • P.picardClass H h = _ at hm
  rw [mul_zsmul, hm, ← eqn, coeff]

theorem projectiveThreeSpaceExistence_proved : ProjectiveThreeSpaceExistenceStatement.{u} := by
  intro k _ _ _
  letI : IsIntegral (DoubleSolidBase k) := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  exact ⟨inferInstanceAs (Nonempty (DoubleSolidBase k)), projectiveThreeSpaceInvariants_proved k⟩

end FanoThreefolds.PanelG
