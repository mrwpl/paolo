import RationalCurves.SplittingNear
import RationalCurves.BigOpenLine
import MiyaokaMori.AlgebraicGeometry.Divisors.OrderOfVanishing.OrdZeroStalkUnit
import MiyaokaMori.AlgebraicGeometry.Modules.Flat.SaturatedLineSubsheaf

/-! Saturation forces a subbundle at every point of codimension one.
The two free stalks are obtained separately from the PID argument. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {X : Scheme.{u}} {T V E : X.Modules}

theorem torsion_free_sub (i : V ⟶ E) [Mono i] (hf : E.IsTorsionFree) :
    V.IsTorsionFree := by
  intro x
  have := hf x
  have hinj : Function.Injective (moduleStalkMap X x i) := by
    apply TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective (f := i.mapPresheaf)
    intro U
    exact injective_section i _
  exact hinj.moduleIsTorsionFree _ (fun r m => LinearMap.map_smul _ r m)

variable [IsIntegral X] [IsLocallyNoetherian X] [T.IsLocallyFree] [T.IsFiniteType]
    [V.IsCoherent] (i : V ⟶ dualSheaf T) [Mono i]

theorem quotient_coherent : (cokernel i).IsCoherent := by
  have : (dualSheaf T).IsLocallyFree := isLocallyFree_of_iso (dualSheafIsoOld T).symm (isLocallyFree_dual' T)
  have : (dualSheaf T).IsFiniteType :=
    isFiniteType_of_iso (dualSheafIsoOld T).symm (isFiniteType_dual T inferInstance)
  have : (dualSheaf T).IsCoherent := isCoherent_of_isLocallyFree _
  have : (dualSheaf T).IsQuasicoherent := IsCoherent.quasicoherent
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  have : (cokernel i).IsQuasicoherent := (isQuasicoherent_kernel i).2
  exact isCoherent_of_epi (cokernel.π i)

theorem big [X.IsRegular] (sat : (cokernel i).IsTorsionFree)
    {x : X} (hx : x ∈ regular i) :
    Hartogs.Big (regular i) := by
  refine ⟨((genericPoint_spec X).mem_open_set_iff (regular i).2).mpr (by exact ⟨x,trivial,hx⟩),?_⟩
  intro y hy
  have := Scheme.isDiscreteValuationRing_stalk_of_isRegular y hy
  have : (dualSheaf T).IsLocallyFree := isLocallyFree_of_iso (dualSheafIsoOld T).symm (isLocallyFree_dual' T)
  have : (dualSheaf T).IsFiniteType :=
    isFiniteType_of_iso (dualSheafIsoOld T).symm (isFiniteType_dual T inferInstance)
  have := quotient_coherent i
  apply split_near i
  · have : Module.Finite (X.presheaf.stalk y) (V.stalk y) := finite_stalk_of_isCoherent _ y
    have : Module.IsTorsionFree (X.presheaf.stalk y) (V.stalk y) :=
      torsion_free_sub i (isTorsionFree_of_isLocallyFree _) y
    exact Module.free_of_finite_type_torsion_free'
  · have : Module.Finite (X.presheaf.stalk y) ((cokernel i).stalk y) :=
      finite_stalk_of_isCoherent _ y
    have : Module.IsTorsionFree (X.presheaf.stalk y) ((cokernel i).stalk y) := sat y
    exact Module.free_of_finite_type_torsion_free'

end
end RationalCurves.Pfaffian
