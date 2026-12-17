import FanoThreefolds.PanelEResidualLcProperWitness
import FanoThreefolds.PanelEResidualLcCentreSupport
import FanoThreefolds.PanelEResidualLcCentreNormal
import FanoThreefolds.PanelEResidualLcCentreRestriction
import FanoThreefolds.PanelEPointCentreGeometry

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MMP.Mori

namespace FanoThreefolds.PanelE

/-- The restriction and the two definitions of minimal centre refer to the
same reduced subscheme. An effective lc pair and one discrepancy witness suffice. -/
theorem exists_normal_minimal_centre_with_extension
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (s : X ⟶ Spec (.of ℂ)) (proj : IsProjectiveMorphism s)
    {n : ℕ} {K M : Divisor X} {B : QDivisor X} (lc : IsLcPair s n K B)
    (eff : B.IsEffective) (cart : M.IsCartier)
    (amp : (Divisor.toQDivisor M - (Divisor.toQDivisor K + B)).IsAmple)
    (v : DivisorOver ℂ s) (disc : IsDiscrepancy s n K B v (-1)) :
    ∃ W : IrreducibleCloseds X, (W : Set X) ⊆ v.center ∧
      let Z : Closeds X := ⟨(W : Set X), W.isClosed⟩
      let I := Scheme.IdealSheafData.vanishingIdeal Z
      IsIntegral I.subscheme ∧ IsNormal I.subscheme ∧
      Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
        M.divisorialSheaf).val.app (op ⊤)) ∧
      (∃ F : DivisorOver ℂ s, MMP.Intersection.IsLogDiscrepancy s n B.toRDivisor F 0 ∧
        Set.range I.subschemeι = (F.center : Set X)) ∧
      ∀ F : DivisorOver ℂ s, MMP.Intersection.IsLogDiscrepancy s n B.toRDivisor F 0 →
        (F.center : Set X) ⊆ Set.range I.subschemeι → (F.center : Set X) = Set.range I.subschemeι := by
  classical
  letI : IsNoetherian X := {}
  obtain ⟨w, hw, sub, mini⟩ := exists_minimal_divisorCentre_under s
    (fun e => IsDiscrepancy s n K B e (-1)) v disc
  let W := w.center
  let Z : Closeds X := ⟨(W : Set X), W.isClosed⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have supportInfo : Set.range I.subschemeι = (W : Set X) ∧ IsIntegral I.subscheme :=
    LcCentre.support_and_integral W
  have normal : IsNormal I.subscheme := LcCentre.normal_of_minimal_divisor proj lc eff w hw mini
  have onto : Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
      M.divisorialSheaf).val.app (op ⊤)) :=
    LcCentre.restriction_on_one_centre s proj lc eff cart amp w hw
  obtain ⟨F, same, hF⟩ := exists_proper_logZero_sameCentre lc.1 hw
  refine ⟨W, sub, supportInfo.2, normal, onto,
    ⟨F, hF, supportInfo.1.trans (congrArg (fun V : IrreducibleCloseds X => (V : Set X)) same.symm)⟩, ?_⟩
  intro E logZero incl
  have minusOne : IsDiscrepancy s n K B E (-1) := LcCentre.discrepancy_neg_one_of_logZero lc.1 logZero
  have equalCentre : E.center = W := mini E minusOne (incl.trans supportInfo.1.subset)
  exact (congrArg (fun V : IrreducibleCloseds X => (V : Set X)) equalCentre).trans supportInfo.1.symm

end FanoThreefolds.PanelE
