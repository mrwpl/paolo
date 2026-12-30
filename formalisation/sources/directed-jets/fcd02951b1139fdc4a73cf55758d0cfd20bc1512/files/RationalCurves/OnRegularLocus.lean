import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.PullbackShortExactLocallyFree
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ModulesPullbackRank
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.ModulesFiniteTypeInstances
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.ModulesIsoTransport

/-! Restrict to the regular open before pulling back by the section.
This comparison does not require local freeness on all of X. -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {X Y : Scheme.{u}} (b : Y ⟶ X) (s : X ⟶ Y) (hs : s ≫ b = 𝟙 X)
  (V : X.Modules) (U : X.Opens)

def overOpen :
    (Scheme.Modules.pullback (b ∣_ U)).obj ((Scheme.Modules.pullback U.ι).obj V) ≅
      (Scheme.Modules.pullback (b ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback b).obj V) :=
  (pullbackComp (b ∣_ U) U.ι ≪≫ pullbackCongr (morphismRestrict_ι b U) ≪≫
    (pullbackComp (b ⁻¹ᵁ U).ι b).symm).app V

include hs in
theorem section_exact (S : ShortComplex Y.Modules) (e : (Scheme.Modules.pullback b).obj V ≅ S.X₃)
    (h : S.ShortExact)
    [((Scheme.Modules.pullback U.ι).obj V).IsLocallyFree]
    [((Scheme.Modules.pullback U.ι).obj V).IsFiniteType] :
    (S.map (Scheme.Modules.pullback (U.ι ≫ s))).ShortExact := by
  let O := b ⁻¹ᵁ U
  let F := (Scheme.Modules.pullback U.ι).obj V
  let S' := S.map (Scheme.Modules.pullback O.ι)
  have h' : S'.ShortExact := shortExact_map_pullback_of_isOpenImmersion _ h
  let e' : (Scheme.Modules.pullback (b ∣_ U)).obj F ≅ S'.X₃ :=
    overOpen b V U ≪≫ (Scheme.Modules.pullback O.ι).mapIso e
  have : S'.X₃.IsLocallyFree :=
    isLocallyFree_of_iso e' (isLocallyFree_pullback (b ∣_ U) F).1
  have : S'.X₃.IsFiniteType := isFiniteType_of_iso e' inferInstance
  have hu : U ≤ s ⁻¹ᵁ O := by
    unfold O
    rw [← Scheme.Hom.comp_preimage, hs]
    exact le_rfl
  let j := s.resLE O U hu
  let a : Scheme.Modules.pullback O.ι ⋙ Scheme.Modules.pullback j ≅
      Scheme.Modules.pullback (U.ι ≫ s) :=
    pullbackComp j O.ι ≪≫ pullbackCongr (Scheme.Hom.resLE_comp_ι s hu)
  exact ShortComplex.shortExact_of_iso (S.mapNatIso a) (pullback_shortExact_of_locallyFree j h')

end
end RationalCurves.Tangent
