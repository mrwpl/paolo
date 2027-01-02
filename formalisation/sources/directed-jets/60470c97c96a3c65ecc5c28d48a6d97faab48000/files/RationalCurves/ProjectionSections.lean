import RationalCurves.SerreOnAffine
import MiyaokaMori.AlgebraicGeometry.Cohomology.Basic.SheafHPrimeSections
import MiyaokaMori.AlgebraicGeometry.Cohomology.Basic.SheafCohomologyTopIso
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.TensorRightInvertibleEquivalence

/-! Surjectivity on sections over the given open follows from
vanishing on the corresponding open subscheme. Apply this to
a short exact sequence tensored on the right by a line bundle. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.RelativeSerre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {X Y C : Scheme.{u}}


theorem lift_on_open (S : ShortComplex X.Modules) (hS : S.ShortExact) (U : X.Opens)
    (h : Subsingleton (Sheaf.H ((Scheme.Modules.pullback U.ι).obj S.X₁).toAddCommGrpSheaf 1)) :
    Function.Surjective (S.g.app U) := by
  have hopen := shortExact_map_pullback_of_isOpenImmersion U.ι hS
  let T := S.map (Scheme.Modules.pullback U.ι)
  haveI : Subsingleton (T.X₁.toAddCommGrpSheaf.H 1) := h
  have hz : Subsingleton (T.X₁.toAddCommGrpSheaf.H' 1 ⊤) :=
    (Sheaf.H'TopAddEquivOpens T.X₁.toAddCommGrpSheaf 1).toEquiv.subsingleton
  let htop : ⊤ ≤ U.ι ⁻¹ᵁ U := (U.ι_preimage_self).ge
  intro s
  obtain ⟨v,hv⟩ := surjective_sections_of_hPrime_one T hopen ⊤ hz
    (pullbackSectionsOn U.ι S.X₃ U ⊤ htop s)
  obtain ⟨t,rfl⟩ := (OnChart.open_top U.ι S.X₂ U.opensRange_ι htop).2 v
  refine ⟨t,(OnChart.open_top U.ι S.X₃ U.opensRange_ι htop).1 ?_⟩
  exact (Tangent.pull_map U.ι S.g t htop).symm.trans hv

theorem twisted_lift (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (M : X.Modules) [M.IsLineBundle] (U : X.Opens)
    (h : Subsingleton (Sheaf.H ((Scheme.Modules.pullback U.ι).obj (S.X₁ ⊗ M)).toAddCommGrpSheaf 1)) :
    Function.Surjective ((S.g ▷ M).app U) := by
  have : (MonoidalCategory.tensorRight M).IsEquivalence :=
    isEquivalence_tensorRight_of_isLineBundle M
  have : Limits.PreservesColimitsOfShape (Discrete PEmpty.{1})
      (MonoidalCategory.tensorRight M) := inferInstance
  have : (MonoidalCategory.tensorRight M).PreservesZeroMorphisms := inferInstance
  exact lift_on_open _ (hS.map_of_exact (MonoidalCategory.tensorRight M)) U h

end
end RationalCurves.RelativeSerre
