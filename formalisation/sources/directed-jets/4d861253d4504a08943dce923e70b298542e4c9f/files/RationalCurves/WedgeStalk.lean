import RationalCurves.DistributionStalk
import MiyaokaMori.AlgebraicGeometry.Modules.ExteriorPower.ExteriorTensorStalk
import MiyaokaMori.AlgebraicGeometry.Modules.ExteriorPower.ExteriorPowerLocallyFree
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! On the regular locus the exterior map splits on stalks.
Compute its source rank from the rank of the distribution there. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Pfaffian MiyaokaMori.ExteriorTensorStalk
universe u
namespace RationalCurves.Reflexive
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3400

variable {X : Scheme.{u}} {T V E : X.Modules} {x : X} {r : ℕ}

theorem wedge_split (i : V ⟶ E)
    (h : ∃ q, q ∘ₗ moduleStalkMap X x i = LinearMap.id) (r : ℕ) :
    ∃ q, q ∘ₗ moduleStalkMap X x (moduleExteriorMap X r i) = LinearMap.id := by
  obtain ⟨s,hs⟩ := h
  let v := moduleExteriorPowerStalkEquiv X V x r
  let e := moduleExteriorPowerStalkEquiv X E x r
  refine ⟨v.symm.toLinearMap ∘ₗ _root_.exteriorPower.map r s ∘ₗ e.toLinearMap,?_⟩
  apply LinearMap.ext
  intro z
  change v.symm (_root_.exteriorPower.map r s
    (moduleExteriorPowerStalkEquiv X E x r (moduleStalkMap X x (exteriorMap i r) z))) = z
  rw [stalkMap_exteriorMap,← LinearMap.comp_apply,← _root_.exteriorPower.map_comp,hs,
    _root_.exteriorPower.map_id,LinearMap.id_apply]
  exact v.symm_apply_apply z

theorem split_rank [V.IsQuasicoherent] [V.IsFiniteType] [T.IsLocallyFree] [T.IsFiniteType]
    (i : V ⟶ dualSheaf T) (hx : x ∈ splitOpen i r) :
    Module.finrank (X.presheaf.stalk x) ((moduleExteriorPower X V r).presheaf.stalk x) = 1 ∧
      ∃ q, q ∘ₗ moduleStalkMap X x (moduleExteriorMap X r i) = LinearMap.id := by
  obtain ⟨hf,hs⟩ := split_at i hx
  have := finite_stalk_of_isFiniteType V x
  refine ⟨?_,wedge_split i hs r⟩
  have hr := stalk_on_split hx
  unfold rankAtStalk at hr
  let := (X.residue x).hom.toAlgebra
  have : Module.Free (X.presheaf.stalk x) (V.stalk x) := hf
  rw [Module.finrank_baseChange] at hr
  change Module.finrank (X.presheaf.stalk x) (V.presheaf.stalk x) = r at hr
  rw [(moduleExteriorPowerStalkEquiv X V x r).finrank_eq, _root_.exteriorPower.finrank_eq,
    hr, Nat.choose_self]

theorem rank_image [IsIntegral X] [V.IsQuasicoherent] [V.IsFiniteType]
    [T.IsLocallyFree] [T.IsFiniteType] (i : V ⟶ dualSheaf T)
    (hg : genericPoint X ∈ splitOpen i r) :
    Module.finrank X.functionField
      (LinearMap.range (moduleStalkMap X (genericPoint X) (moduleExteriorMap X r i))) = 1 := by
  obtain ⟨h,⟨q,hq⟩⟩ := split_rank i hg
  have inj : Function.Injective (moduleStalkMap X (genericPoint X) (moduleExteriorMap X r i)) :=
    Function.LeftInverse.injective (g := q) (fun a => LinearMap.congr_fun hq a)
  exact (LinearEquiv.ofInjective _ inj).finrank_eq.symm.trans h

end
end RationalCurves.Reflexive
