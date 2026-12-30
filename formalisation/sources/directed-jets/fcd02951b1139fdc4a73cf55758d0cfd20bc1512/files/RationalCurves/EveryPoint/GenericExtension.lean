import RationalCurves.EveryPoint.StalkPoint
import RationalCurves.ProperExtension
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.CurveStalkDVR

/-! Extend a generic map from the actual smooth curve using its
valuation rings, with no restriction on the missing closed points. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

theorem test_dominant (B : Scheme.{u}) [IsIntegral B] : IsDominant (genericTest B) := by
  refine ⟨?_⟩
  intro x
  refine closure_mono (s := {genericPoint B}) ?_ (specializes_iff_mem_closure.mp
    (genericPoint_specializes x))
  apply Set.singleton_subset_iff.mpr
  rw [genericTest,Scheme.range_fromSpecStalk]
  exact specializes_refl _

variable {K : Type u} [Field K] (B : SmoothProjectiveCurve K) {Y : Scheme.{u}}
    [Y.Over (Spec (CommRingCat.of K))] [IsProper (Y ↘ Spec (CommRingCat.of K))]

theorem extend_generic (χ : Spec B.carrier.functionField ⟶ Y)
    (hχ : χ ≫ Y ↘ Spec (CommRingCat.of K) =
      genericTest B.carrier ≫ B.carrier ↘ Spec (CommRingCat.of K)) :
    ∃ σ : B.carrier ⟶ Y, genericTest B.carrier ≫ σ = χ ∧
      σ ≫ Y ↘ Spec (CommRingCat.of K) = B.carrier ↘ Spec (CommRingCat.of K) := by
  obtain ⟨U,hu,g,he,hg⟩ := spread_out_of_isGermInjective'
    (B.carrier ↘ Spec (CommRingCat.of K)) (Y ↘ Spec (CommRingCat.of K)) χ hχ
  let G : B.carrier.PartialMap Y := ⟨U,U.2.dense ⟨_,hu⟩,g⟩
  have htop : G.toRationalMap.domain = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x = genericPoint B.carrier
    · exact G.le_domain_toRationalMap (hx.symm ▸ hu)
    have hc := CurveDegree.closed_off_generic B.dim_one hx
    haveI : IsDiscreteValuationRing (B.carrier.presheaf.stalk x) :=
      B.isDiscreteValuationRing_stalk x (B.coheight_eq_one_of_isClosed x hc)
    exact Extension.at_stalk G hg x
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff,← Limits.terminal.comp_from (Y ↘ Spec (CommRingCat.of K))]
    infer_instance
  obtain ⟨σ,hσ⟩ := G.exists_extension_of_domain_eq_top htop
  have : IsDominant U.ι := Opens.isDominant_ι G.dense_domain
  have hs : U.ι ≫ σ = g := hσ
  refine ⟨σ,?_,ext_of_isDominant U.ι ?_⟩
  · rw [genericTest,← U.fromSpecStalkOfMem_ι _ hu,Category.assoc,hs,← he]
  · rw [← Category.assoc,hs,hg]


end
end RationalCurves.EveryPoint
