import FanoThreefolds.APIPicardComparisonUnit01
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

open AlgebraicGeometry CategoryTheory
open MMP.Mori (NumericalCurveClasses numericalDivisorGroup)
universe u
namespace FanoThreefolds.PanelG.API20261208

theorem picardComparisonStatement_proved : PicardComparisonStatement.{u} := by
  refine fun k _ _ _ X s _ _ dim ample rho => ?_
  obtain ⟨H, hH, ampleH, gen, _⟩ := rankOneReductionStatement_proved k X s dim ample rho
  letI := hH.toAlgebraicGeometry
  let P : ℤ ≃+ X.picardGroup := AddEquiv.ofBijective _ gen
  refine ⟨⟨P.symm⟩, ?_, ?_⟩
  · intro n hn a b eqn
    apply P.symm.injective
    apply zsmul_right_injective hn
    exact (map_zsmul P.symm n a).symm.trans
      ((congrArg P.symm eqn).trans (map_zsmul P.symm n b))
  · letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
    obtain ⟨C⟩ := exists_properCurve_of_dim_three s dim
    have nonzero := numericalDegree_ne_zero_of_ample s H C ampleH
    have closureEq := numericalDivisorGroup_eq_zmultiples_degree s H gen.surjective
    letI : HasUniqueDiv (Module.Dual ℝ (NumericalCurveClasses s)) := .of_isTorsionFree ℝ _
    let N : ℤ ≃+ numericalDivisorGroup s :=
      (AddSubgroup.zmultiplesEquivInt nonzero).symm.trans (AddEquiv.addSubgroupCongr closureEq.symm)
    refine ⟨P.symm.trans N, ?_⟩
    intro L hL
    letI := hL.toAlgebraicGeometry
    obtain ⟨n, hn⟩ := P.surjective (X.picardClass L hL)
    change (N (P.symm (X.picardClass L hL))).val = NumericalCurveClasses.degree s L
    rw [← hn, P.symm_apply_apply]
    change ((AddSubgroup.zmultiplesEquivInt nonzero).symm n).val = _
    rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply]
    exact (numericalDegree_of_picardClass_eq_zsmul s H L n hn.symm).symm

end FanoThreefolds.PanelG.API20261208
