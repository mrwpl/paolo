import RationalCurves.SupportDevissage
import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.ClosedImmersionUnitIsoOfAnnihilated
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ProjectionFormulaClosedImmersion
import MiyaokaMori.AlgebraicGeometry.Modules.Flat.FlatFamilyRestrictAffineBase

/-! A subsheaf of a pushforward from a closed subscheme is itself
a pushforward from that subscheme. Check the annihilator on stalks. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.CoherentDevissage
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (N : Z.Modules)
  (F : X.Modules) (j : F ⟶ (Scheme.Modules.pushforward i).obj N) [Mono j]

include j in
theorem sub_annihilated (z : Z) (a : X.presheaf.stalk (i z))
    (ha : a ∈ RingHom.ker (i.stalkMap z).hom) (m : F.stalk (i z)) : a • m = 0 := by
  have hp := stalk_preservesFiniteLimits (i z)
  have hj : Mono ((stalkFunctor (i z)).map j) := preserves_mono_of_preservesLimit _ j
  apply (ModuleCat.mono_iff_injective _).mp hj
  apply (pushforwardStalkMap_bijective i N z).1
  change pushforwardStalkMap i N z (((stalkFunctor (i z)).map j).hom (a • m)) =
    pushforwardStalkMap i N z (((stalkFunctor (i z)).map j).hom 0)
  erw [LinearMap.map_smul, _root_.map_zero, pushforwardStalkMap_smul, _root_.map_zero]
  change i.stalkMap z a = 0 at ha
  rw [ha,zero_smul]

include j in
theorem sub_push :
    Nonempty ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F) ≅ F) := by
  apply nonempty_pushforward_pullback_iso i F (sub_annihilated i N F j)
  refine (support_subset_of_mono j).trans ?_
  intro x hx
  by_contra h
  exact not_nontrivial_iff_subsingleton.mpr
    (subsingleton_stalk_pushforward_of_notMem_range i N x h) hx

end
end RationalCurves.Positivity
